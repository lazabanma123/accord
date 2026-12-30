import Accord.Proof.ClosureReturn
import Accord.Proof.EnterReady

/-! 动态调用在进入前只剩值种类、参数个数及深度三类失败。
    捕获和部分应用本身不消耗堆资源。 -/
namespace Accord.Run.Closure
open Acceptance Entry Physical

variable {code : CheckedProcedures} {f root : Frame} {n d : Nat} {err : String}
    {t : Token} {name : String} {ps : Array Procedure}

private theorem bindVal {α β : Type} (x : α) (k : α → Check β) :
    (Except.ok x >>= k) = k x := rfl

private theorem spread_ready (args : List Value) (a : Frame) (size : Nat) :
    ∃ b ix, Route.spread a args size = .ok (b,ix) := by
  unfold Route.spread
  generalize (⟨{exec := a.exec},Std.toStream [:size]⟩ : Frame × Std.Legacy.Range) = start
  induction args generalizing start with
  | nil => exact ⟨_,_,rfl⟩
  | cons v vs ih =>
    rw [List.forIn_cons]
    split
    · exact ⟨_,_,rfl⟩
    exact ih _

theorem captured (enough : CallStack.need (.function name n) ≤ f.stack.length) :
    ∃ g, step ps d f (.function name n) = .ok g := by
  obtain ⟨vs,rest,ok,_⟩ := pop_ready (count := n) enough
  simp only [step,executeOp,ok,bindVal]
  exact ⟨_,rfl⟩

inductive Refused (ps : Array Procedure) (f : Frame) (d : Nat) (t : Token) (n : Nat) :
    String → Prop where
  | kind (args rest v a) : popArgs f n = .ok (args,rest) → pop rest = .ok (v,a) →
      (∀ k xs, v ≠ .closure k xs) → Refused ps f d t n (t.error "调用目标不是函数")
  | arity {q : Procedure} {a : Frame} {name : String} : Route.Loaded f a n name args →
      ps.find? (·.name == name) = some q → q.arity < args.length →
      Refused ps f d t n (t.error "ARITY: 参数过多")
  | depth {q : Procedure} {a : Frame} {name : String} : Route.Loaded f a n name args →
      ps.find? (·.name == name) = some q → args.length = q.arity → 128 ≤ d →
      Refused ps f d t n (t.error "LIMIT: 调用过深")

theorem refused (src : Origin.Sourced code.items f) (tracked : Tracked root f)
    (enough : CallStack.need (.apply t n) ≤ f.stack.length)
    (blocked : ∀ run, executeOp code.items d run f (.apply t n) = .error err) :
    Refused code.items f d t n err := by
  have size : n+1 ≤ f.stack.length := enough
  obtain ⟨args,rest,read,_⟩ := pop_ready (f := f) (count := n) (by omega)
  have more := popArgs_count read
  have callable : ∃ v a, pop rest = .ok (v,a) := by
    cases stack : rest.stack with
    | nil => simp [stack] at more; omega
    | cons v vs => simp [pop,stack]; exact ⟨_,_,rfl⟩
  obtain ⟨value,a,popped⟩ := callable
  have same : a = {f with stack := a.stack} := by rw [pop_shape popped,popArgs_shape read]
  have fail := blocked (fun _ _ => .error "")
  cases value with
  | scalar | bytes | record | fixedArray =>
    all_goals
      have e : t.error "调用目标不是函数" = err := by
        apply Except.error.inj (α := Frame)
        rw [←fail]; simp only [executeOp,read,bindVal,popped]; rfl
      rw [←e]
      exact .kind _ _ _ _ read popped (by intro k xs eq; contradiction)
  | closure name bound =>
    have load : Route.Loaded f a n name (bound ++ args) := ⟨_,_,_,read,popped,rfl⟩
    obtain ⟨q,pick,_⟩ := target (code := code) (src.loaded load).1
    by_cases under : (bound ++ args).length < q.arity
    · simp only [executeOp,read,bindVal,popped,pick,under,↓reduceIte] at fail
      contradiction
    by_cases over : ((bound ++ args).length != q.arity) = true
    · simp only [executeOp,read,bindVal,popped,pick,under,over,↓reduceIte] at fail
      have ne : (bound ++ args).length ≠ q.arity := by simpa using over
      cases fail
      exact .arity load pick (by omega)
    have eq : (bound ++ args).length = q.arity := by simpa using over
    by_cases deep : d ≥ 128
    · simp only [executeOp,read,bindVal,popped,pick,under,over,deep,↓reduceIte] at fail
      cases fail
      exact .depth load pick eq deep
    obtain ⟨s,ix,fill⟩ := spread_ready (bound ++ args) a q.arity
    have runtime : s.exec.syntaxHost = none := by
      rw [Route.spread_shape fill,same]; exact tracked.runtime
    have host : syntaxCall? q s = .ok none := by simp only [syntaxCall?,runtime]; rfl
    have impossible (msg : String) : msg = err := by
      have stop := blocked (fun _ _ => .error msg)
      have look : executeOp code.items d (fun _ _ => .error msg) f (.apply t n) = (do
          let (start,_) ← Route.spread a (bound ++ args) q.arity
          match ← syntaxCall? q start with
          | some frame => restore a frame
          | none => (.error msg : Check Frame) >>= restore a) := by
        simp only [executeOp,read,bindVal,popped,pick,under,over,deep,↓reduceIte,Bool.false_eq_true]
        rfl
      rw [look,fill,bindVal] at stop
      simp only [host,bindVal] at stop
      cases stop; rfl
    exact False.elim ((by decide : ("" : String) ≠ "x") ((impossible "").trans (impossible "x").symm))

end Accord.Run.Closure
