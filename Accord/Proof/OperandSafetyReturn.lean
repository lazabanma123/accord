import Accord.Proof.MemoryReady

/-! 过程返回普通值时，恢复后的栈顶就是实际返回值。
    共享堆路径经过 resume，独立帧以及闭包的完整应用经过 finish。 -/
namespace Accord.Run.Entry.Operand
open Physical

variable {caller done g : Frame} {args : List (Passing × Nat)} {target : Option Nat} {v : Value}

private theorem finish_value (ok : finish done = .ok v) : done.result = some v := by
  unfold finish at ok
  repeat' first | contradiction | split at ok
  obtain ⟨_,_,eq⟩ := bind_ok ok
  cases eq
  assumption

private theorem resume_stack {out : Frame} {ports handed}
    (ok : resume caller done out ports handed = .ok g) : g.stack = out.stack := by
  unfold resume at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  obtain ⟨⟨⟩,_,last⟩ := bind_ok rest
  cases last
  split <;> rfl

theorem leaves_value (back : leave caller done args none target none = .ok g)
    (result : done.result = some v) : ∃ tail, g.stack = v :: tail := by
  cases layout : done.bundle with
  | some => simp only [leave,layout,ResultPorts.compatible] at back; contradiction
  | none =>
    simp only [leave,layout,ResultPorts.compatible,↓reduceIte,Option.getD_none,
      List.forIn_nil,pure_bind,result,Option.isNone_none] at back
    obtain ⟨_,_,last⟩ := bind_ok back
    clear back
    repeat' first | contradiction | split at last
    · obtain ⟨_,fin,out⟩ := bind_ok last
      cases out
      cases Option.some.inj ((finish_value fin).symm.trans result)
      exact ⟨_,rfl⟩
    · exact ⟨_,resume_stack last⟩

theorem leaves_scalar (back : leave caller done args none target none = .ok g)
    (result : ∃ k, done.result = some (.scalar k)) : Memory.Scalar g := by
  obtain ⟨k,value⟩ := result
  exact ⟨k,leaves_value back value⟩

theorem restore_value (back : restore caller done = .ok g)
    (result : done.result = some v) : g.stack = v :: caller.stack := by
  unfold restore at back
  obtain ⟨_,fin,out⟩ := bind_ok back
  cases out
  cases Option.some.inj ((finish_value fin).symm.trans result)
  rfl

theorem restore_scalar (back : restore caller done = .ok g)
    (result : ∃ k, done.result = some (.scalar k)) : Memory.Scalar g := by
  obtain ⟨k,value⟩ := result
  exact ⟨k,_,restore_value back value⟩

/-- 绑定实参只写入传值和资源列。即使调用者已有返回值，也不会带到新帧中。 -/
theorem direct_blank {a b c args cross} (entered : enter a args cross = .ok (b,c)) :
    c.result = none := by
  unfold enter at entered
  obtain ⟨⟨_,_⟩,_,more⟩ := bind_ok entered
  cases cross <;> dsimp only [Bool.false_eq_true,↓reduceIte] at more
  all_goals
    repeat' first | contradiction | split at more
    obtain ⟨_,fold,eq⟩ := bind_ok more
    cases eq
    refine fold_ok (fun z : List Value × Frame × List Input.Site × Std.Legacy.Range =>
      z.2.1.result = none) rfl fold ?_
    rintro ⟨mode,id⟩ _ z blank t hit
    clear entered more fold
    dsimp only at hit
    repeat' first | contradiction | split at hit
    all_goals cases hit; exact blank

private theorem ok_then {α β} (x : α) (k : α → Check β) : (Except.ok x >>= k) = k x := rfl

/-- 部分应用对任意子执行器都返回闭包。选择立即报错的执行器，
    排除已给齐实参并实际进入函数体的情形。 -/
theorem partial_arity {a caller : Frame} {ps : Array Procedure} {d name args n t} {p : Procedure}
    (plain : a.exec.syntaxHost = none) (pick : ps.find? (·.name == name) = some p)
    (load : Route.Loaded a caller n name args)
    (save : ∀ run, executeOp ps d run a (.apply t n) =
      .ok {caller with stack := .closure name args :: caller.stack}) :
    args.length < p.arity := by
  obtain ⟨xs,rest,bound,popargs,popped,rfl⟩ := load
  have trial := save (fun _ _ => .error "entered")
  by_cases under : (bound ++ xs).length < p.arity
  · exact under
  by_cases over : ((bound ++ xs).length != p.arity) = true
  · simp only [executeOp,popargs,ok_then,popped,pick,under,over,↓reduceIte] at trial
    contradiction
  by_cases limit : d ≥ 128
  · simp only [executeOp,popargs,ok_then,popped,pick,under,over,limit,↓reduceIte] at trial
    contradiction
  have look (run : Evaluator) : executeOp ps d run a (.apply t n) = (do
      let (start,_) ← Route.spread caller (bound ++ xs) p.arity
      match ← syntaxCall? p start with
      | some frame => restore caller frame
      | none => run p.code start >>= restore caller) := by
    simp only [executeOp,popargs,ok_then,popped,pick,under,over,limit,↓reduceIte,Bool.false_eq_true]
    rfl
  rw [look] at trial
  obtain ⟨⟨start,ix⟩,fill,result⟩ := bind_ok trial
  have runtime : start.exec.syntaxHost = none := by
    rw [Route.spread_shape fill,pop_shape popped,popArgs_shape popargs]
    exact plain
  have bypass : syntaxCall? p start = .ok none := by simp only [syntaxCall?,runtime]; rfl
  simp only [bypass,ok_then] at result
  contradiction

end Accord.Run.Entry.Operand
