import Accord.Proof.FrameReturn
import Accord.Proof.Acceptance

/-! 从执行器本身分解调用。对任意替换的子执行函数等式都成立，
    因此不能用同名但未实际进入的过程、错误的实参帧或另一条返回路径充当见证。 -/
namespace Accord.Run
open Physical

abbrev Evaluator := Code → Frame → Check Frame
abbrev ChildProof := Procedure → Frame → Prop

def Keeps (root : Frame) (r : Check Frame) : Prop :=
  ∀ g, r = .ok g → Tracked root g

def Cross (p : Procedure) (args : List Input.Arg) (outputs : Option (List (Nat × Ty))) :=
  outputs.isSome || p.output.isSome || args.any (·.1.heap)

def stamp (f : Frame) (s : String) : Frame := {f with exec.events := f.exec.events.map (·.push s)}

def back (p : Procedure) (caller : Frame) (args : List Input.Arg)
    (target : Option Nat) (outputs : Option (List (Nat × Ty))) (done : Frame) : Check Frame := do
  let f ← leave caller done args p.output target outputs
  return stamp f s!"Return {p.name}"

def restore (caller done : Frame) : Check Frame := do
  let v ← finish done
  return {caller with exec := done.exec, stack := v :: caller.stack}

def Routed (ps : Array Procedure) (d : Nat) (f : Frame) (op : Op)
    (p : Procedure) (start : Frame) (k : Frame → Check Frame) : Prop :=
  ∀ run : Evaluator, executeOp ps d run f op = (run p.code start >>= k)

def ordinary : Op → Bool
  | .invoke .. | .apply .. => false
  | _ => true

/-- 保留实际弹出的闭包和实参，供来源证明恢复完整的捕获环境。 -/
def Route.Loaded (f caller : Frame) (n : Nat) (name : String) (args : List Value) :=
  ∃ xs rest bound, popArgs f n = .ok (xs,rest) ∧
    pop rest = .ok (.closure name bound,caller) ∧ args = bound ++ xs

def Route.spread (caller : Frame) (args : List Value) (n : Nat) :
    Check (Frame × Std.Legacy.Range) :=
  forIn args ({exec := caller.exec},Std.toStream [:n]) fun arg z =>
    match Std.Stream.next? z.2 with
    | none => pure (.done z)
    | some (i,tail) => pure (.yield ({z.1 with vars := z.1.vars.insert (i+1) arg},tail))

/-- 当前步可能在子调用前就失败，也可能只执行了部分应用。
    真正进入子过程时，子证明从实际入口开始，且成功返回一定满足归还规则。 -/
inductive Route (ps : Array Procedure) (d : Nat) (sub : ChildProof) (f : Frame) : Op → Prop where
  | basic (plain : ordinary op) : Route ps d sub f op
  | refused (err : String) (reject : ∀ run, executeOp ps d run f op = .error err) :
      Route ps d sub f op
  | partialApp (name : String) (args : List Value) (caller : Frame)
      (load : Route.Loaded f caller n name args)
      (save : ∀ run, executeOp ps d run f (.apply t n) =
        .ok {caller with stack := .closure name args :: caller.stack}) :
      Route ps d sub f (.apply t n)
  | invoke {p : Procedure} {caller child : Frame}
      (pick : ps.find? (·.name == t.text) = some p)
      (room : d < 128)
      (modes : args.map Prod.fst = p.modes)
      (entry : enter f args (Cross p args outputs) = .ok (caller,child))
      (mixed : MixedInputs f child args (Cross p args outputs))
      (call : Routed ps d f (.invoke t args target outputs slots) p
        (stamp child s!"Call {p.name}") (back p caller args target outputs))
      (checked : sub p (stamp child s!"Call {p.name}"))
      (handoff : ∀ done g, executeCode ps (d+1) p.code (stamp child s!"Call {p.name}") = .ok done →
        back p caller args target outputs done = .ok g →
        ∃ landed, leave caller done args p.output target outputs = .ok landed ∧
          g = stamp landed s!"Return {p.name}" ∧ Return.Returned caller done landed args (Cross p args outputs)) :
      Route ps d sub f (.invoke t args target outputs slots)
  | apply {p : Procedure} {name : String} {caller start : Frame}
      (pick : ps.find? (·.name == name) = some p)
      (room : d < 128)
      (load : ∃ args ix, Route.Loaded f caller n name args ∧
        args.length = p.arity ∧ Route.spread caller args p.arity = .ok (start,ix))
      (empty : start.env = SHITalgebra.Owner.empty ∧ start.vacant = [])
      (call : Routed ps d f (.apply t n) p start (restore caller))
      (checked : sub p start)
      (handoff : ∀ done g, executeCode ps (d+1) p.code start = .ok done →
        restore caller done = .ok g → Cleared done ∧ Return.Local f g) :
      Route ps d sub f (.apply t n)

namespace Route
variable {ps : Array Procedure} {d : Nat} {sub : ChildProof} {root f : Frame}

def Children (ps : Array Procedure) (d : Nat) (sub : ChildProof) : Prop :=
  ∀ p ∈ ps, d < 128 → ∀ start, Tracked start start →
    sub p start ∧ Keeps start (executeCode ps (d+1) p.code start)

private theorem ok_then {α β} (x : α) (k : α → Check β) : (Except.ok x >>= k) = k x := rfl

private theorem blocked {op e} (reject : ∀ run, executeOp ps d run f op = .error e) :
    Route ps d sub f op ∧ Keeps root (Acceptance.step ps d f op) :=
  ⟨.refused _ reject,fun _ ok => by unfold Acceptance.step at ok; rw [reject] at ok; contradiction⟩

private theorem syntax_none {p : Procedure} {child : Frame} (plain : child.exec.syntaxHost = none) :
    syntaxCall? p child = .ok none := by simp only [syntaxCall?,plain]; rfl

private theorem modes_eq {ms ns : List Passing} (same : (ms == ns) = true) : ms = ns := by
  letI : LawfulBEq Passing := {
    rfl := by intro m; cases m <;> rfl
    eq_of_beq := by intro m n hit; cases m <;> cases n <;> first | rfl | contradiction }
  exact beq_iff_eq.mp same

theorem invoke_step {t args target outputs slots} (h : Tracked root f) (next : Children ps d sub) :
    let op := Op.invoke t args target outputs slots
    Route ps d sub f op ∧ Keeps root (Acceptance.step ps d f op) := by
  dsimp only
  cases pick : ps.find? (·.name == t.text) with
  | none =>
    have blocked (run : Evaluator) : executeOp ps d run f (.invoke t args target outputs slots) =
        .error (t.error "函数不存在") := by simp only [executeOp,pick]; rfl
    exact Route.blocked blocked
  | some p =>
    by_cases fit : (args.map Prod.fst == p.modes && target.isSome == p.output.isSome) = true
    case neg =>
      have blocked (run : Evaluator) : executeOp ps d run f (.invoke t args target outputs slots) =
          .error (t.error "RESOURCE: 调用点与函数契约不一致") := by simp only [executeOp,pick,fit]; rfl
      exact Route.blocked blocked
    by_cases limit : d ≥ 128
    · have blocked (run : Evaluator) : executeOp ps d run f (.invoke t args target outputs slots) =
          .error (t.error "LIMIT: 调用过深") := by simp only [executeOp,pick,fit,↓reduceIte,limit]; rfl
      exact Route.blocked blocked
    have room : d < 128 := by omega
    cases entered : enter f args (Cross p args outputs) with
    | error e =>
      have blocked (run : Evaluator) : executeOp ps d run f (.invoke t args target outputs slots) =
          .error e := by unfold Cross at entered; simp only [executeOp,pick,fit,↓reduceIte,limit,entered]; rfl
      exact Route.blocked blocked
    | ok pair =>
      obtain ⟨caller,child⟩ := pair
      obtain ⟨same,mixed⟩ := enter_mixed entered
      let start := stamp child s!"Call {p.name}"
      have hc : Tracked root caller := by rw [same]; exact h.same rfl rfl rfl rfl rfl rfl
      have plain : start.exec.syntaxHost = none := by
        change child.exec.syntaxHost = _
        rw [mixed.exec,h.runtime]
      have bound : Within child := mixed.within h.toWithin (by intro any; simp only [Cross,any,Bool.or_true])
      have init : Tracked start start :=
        Tracked.start ⟨bound.names,bound.data,bound.epochs⟩ plain mixed.released (by
          change Attached child.heap child.trees
          rw [mixed.heap,mixed.trees]
          split
          · exact h.attached
          · intro _ _; simp)
      obtain ⟨cert,post⟩ := next p (Array.mem_of_find?_eq_some pick) room start init
      have route : Routed ps d f (.invoke t args target outputs slots) p start
          (back p caller args target outputs) := by
        intro run
        have none := syntax_none (p := p) plain
        unfold Cross at entered
        dsimp only [start,stamp] at none
        simp only [executeOp,pick,fit,↓reduceIte,limit,entered,ok_then,none]
        rfl
      have landed (done g) (ran : executeCode ps (d+1) p.code start = .ok done)
          (res : back p caller args target outputs done = .ok g) :
          ∃ b, leave caller done args p.output target outputs = .ok b ∧
            g = stamp b s!"Return {p.name}" ∧ Tracked root b ∧
            Return.Returned caller done b args (Cross p args outputs) := by
        obtain ⟨b,pass,eq⟩ := bind_ok res
        cases eq
        refine ⟨b,pass,rfl,Return.returned hc (post done ran) ?_ pass⟩
        intro cross
        change Cross p args outputs = true at cross
        change child.heap = _
        rw [mixed.heap,ite_eq_left cross,same]
      refine ⟨.invoke pick room (modes_eq (Bool.and_eq_true_iff.mp fit).1)
        entered mixed route cert ?_,?_⟩
      · intro done g ran res
        obtain ⟨b,pass,eq,_,backward⟩ := landed done g ran res
        exact ⟨b,pass,eq,backward⟩
      · intro g ok
        unfold Acceptance.step at ok
        rw [route] at ok
        obtain ⟨done,ran,res⟩ := bind_ok ok
        obtain ⟨b,_,rfl,kept,_⟩ := landed done g ran res
        exact kept.same rfl rfl rfl rfl rfl rfl

theorem spread_shape {caller args n start ix}
    (filled : spread caller args n = .ok (start,ix)) :
    start = {exec := caller.exec,vars := start.vars} := by
  unfold spread at filled
  refine fold_ok (fun p : Frame × Std.Legacy.Range => p.1 = {exec := caller.exec,vars := p.1.vars})
    rfl filled ?_
  intro _ _ p hp t hit
  split at hit <;> cases hit <;> dsimp only [ForInStep.value] <;> rw [hp]

theorem apply_step {t n} (h : Tracked root f) (next : Children ps d sub) :
    Route ps d sub f (.apply t n) ∧ Keeps root (Acceptance.step ps d f (.apply t n)) := by
  cases popargs : popArgs f n with
  | error e => exact blocked (e := e) (by intro run; simp only [executeOp,popargs]; rfl)
  | ok pair =>
    obtain ⟨args,rest⟩ := pair
    cases popped : pop rest with
    | error e => exact blocked (e := e) (by intro run; simp only [executeOp,popargs,ok_then,popped]; rfl)
    | ok loaded =>
      obtain ⟨funval,caller⟩ := loaded
      have same : caller = {f with stack := caller.stack} := by
        rw [pop_shape popped,popArgs_shape popargs]
      cases funval with
      | scalar | record | bytes | fixedArray =>
        exact blocked (e := t.error "调用目标不是函数") (by
          intro run; simp only [executeOp,popargs,ok_then,popped]; rfl)
      | closure name bound =>
        cases pick : ps.find? (·.name == name) with
        | none =>
          exact blocked (e := t.error "函数不存在") (by
            intro run; simp only [executeOp,popargs,ok_then,popped,pick]; rfl)
        | some p =>
          by_cases under : (bound ++ args).length < p.arity
          · have save (run : Evaluator) : executeOp ps d run f (.apply t n) =
                .ok {caller with stack := .closure name (bound ++ args) :: caller.stack} := by
              simp only [executeOp,popargs,ok_then,popped,pick,under,↓reduceIte]; rfl
            refine ⟨.partialApp _ _ _ ⟨_,_,_,popargs,popped,rfl⟩ save,?_⟩
            intro g ok
            unfold Acceptance.step at ok
            rw [save] at ok
            cases ok
            rw [same]
            exact h.same rfl rfl rfl rfl rfl rfl
          by_cases over : ((bound ++ args).length != p.arity) = true
          · exact blocked (e := t.error "ARITY: 参数过多") (by
              intro run; simp only [executeOp,popargs,ok_then,popped,pick,under,over,↓reduceIte]; rfl)
          by_cases limit : d ≥ 128
          · exact blocked (e := t.error "LIMIT: 调用过深") (by
              intro run; simp only [executeOp,popargs,ok_then,popped,pick,under,over,limit,↓reduceIte]; rfl)
          have room : d < 128 := by omega
          have look (run : Evaluator) : executeOp ps d run f (.apply t n) = (do
              let (start,_) ← spread caller (bound ++ args) p.arity
              match ← syntaxCall? p start with
              | some frame => restore caller frame
              | none => run p.code start >>= restore caller) := by
            simp only [executeOp,popargs,ok_then,popped,pick,under,over,limit,↓reduceIte,Bool.false_eq_true]
            rfl
          cases fill : spread caller (bound ++ args) p.arity with
          | error e => exact blocked (e := e) (by intro run; rw [look,fill]; rfl)
          | ok pair =>
            obtain ⟨start,ix⟩ := pair
            have shape := spread_shape fill
            have init : Tracked start start := by
              rw [shape,same]
              exact Tracked.start ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩ h.runtime rfl (by intro _ _; simp)
            obtain ⟨cert,post⟩ := next p (Array.mem_of_find?_eq_some pick) room start init
            have route : Routed ps d f (.apply t n) p start (restore caller) := by
              intro run
              rw [look,fill,ok_then]
              simp only [syntax_none (p := p) init.runtime,ok_then]
            have returned (done g) (ran : executeCode ps (d+1) p.code start = .ok done)
                (res : restore caller done = .ok g) :
                Tracked root g ∧ Cleared done ∧ Return.Local f g := by
              obtain ⟨v,fin,eq⟩ := bind_ok res
              cases eq
              have child := post done ran
              rw [same]
              exact ⟨h.same rfl rfl rfl rfl (child.runtime.trans h.runtime.symm) rfl,
                finish_cleared child.toWithin fin,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
            have empty : start.env = SHITalgebra.Owner.empty ∧ start.vacant = [] := by
              rw [shape]; exact ⟨rfl,rfl⟩
            have exactSize : (bound ++ args).length = p.arity := by simpa using over
            refine ⟨.apply pick room ⟨_,_,⟨_,_,_,popargs,popped,rfl⟩,exactSize,fill⟩
              empty route cert (fun done g hit ret => (returned done g hit ret).2),?_⟩
            intro g ok
            unfold Acceptance.step at ok
            rw [route] at ok
            obtain ⟨done,ran,res⟩ := bind_ok ok
            exact (returned done g ran res).1

end Route
end Accord.Run
