import Accord.Proof.FrameStep
import Accord.Proof.PrefixSafety

/-! 还原实际指令之间的中间帧。扣费与弹出条件不产生资源指令。
    中断点单独保存失败原因，已完成的序列不包含那条失败的指令。 -/
namespace Accord.Run
open Physical Acceptance

inductive Walk (ps : Array Procedure) (d : Nat) (sub : ChildProof) (root : Frame) :
    Frame → List Op → Frame → Prop where
  | nil : Tracked root f → Walk ps d sub root f [] f
  | clock : Tracked root f → tick f = .ok g → Walk ps d sub root g xs t → Walk ps d sub root f xs t
  | test : Tracked root f → popCond f = .ok (c,g) → Walk ps d sub root g xs t → Walk ps d sub root f xs t
  | one : Tracked root f → Route ps d sub f op → step ps d f op = .ok g →
      Walk ps d sub root g xs t → Walk ps d sub root f (op :: xs) t

/-- 失败的指令不计入已完成序列，但必须真的能紧跟该前缀。
    子帧可能在这条调用中已经执行，所以还要取得这条指令的静态检查。 -/
inductive Stop (ps : Array Procedure) (d : Nat) (sub : ChildProof) (f : Frame)
    (code : Code) (xs : List Op) : String → Prop where
  | clock : tick f = .error e → Stop ps d sub f code xs e
  | test : popCond f = .error e → Stop ps d sub f code xs e
  | limit : Stop ps d sub f code xs "LIMIT: 超出解释步数"
  | op : ExecutionPrefix code (xs ++ [op]) → Route ps d sub f op → step ps d f op = .error e → Stop ps d sub f code xs e

variable {ps : Array Procedure} {d : Nat} {sub : ChildProof} {root f g m : Frame}
  {ops xs ys : List Op} {code : Code} {exit : Option Exit} {e : String}

theorem Stop.place {outer ys} (stop : Stop ps d sub f code xs e)
    (put : ∀ op, ExecutionPrefix code (xs ++ [op]) → ExecutionPrefix outer (ys ++ [op])) :
    Stop ps d sub f outer ys e := by
  cases stop with
  | clock err => exact .clock err
  | test err => exact .test err
  | limit => exact .limit
  | op pre call err => exact .op (put _ pre) call err

namespace Walk
theorem first (w : Walk ps d sub root f ops g) : Tracked root f := by cases w <;> assumption

theorem last (w : Walk ps d sub root f ops g) : Tracked root g := by induction w <;> assumption

theorem append (x : Walk ps d sub root f xs m) (y : Walk ps d sub root m ys g) :
    Walk ps d sub root f (xs ++ ys) g := by
  induction x with
  | nil => exact y
  | clock h t _ ih => exact .clock h t (ih y)
  | test h c _ ih => exact .test h c (ih y)
  | one h call ok _ ih => exact .one h call ok (ih y)

theorem split (w : Walk ps d sub root f ops g) (eq : ops = xs ++ ys) :
    ∃ mid, Walk ps d sub root f xs mid ∧ Walk ps d sub root mid ys g := by
  induction w generalizing xs with
  | nil h =>
    simp at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨_,.nil h,.nil h⟩
  | clock h t _ ih =>
    obtain ⟨_,pre,tail⟩ := ih eq
    exact ⟨_,.clock h t pre,tail⟩
  | test h c _ ih =>
    obtain ⟨_,pre,tail⟩ := ih eq
    exact ⟨_,.test h c pre,tail⟩
  | one h call ok rest ih =>
    cases xs with
    | nil =>
      simp at eq
      subst ys
      exact ⟨_,.nil h,.one h call ok rest⟩
    | cons op tail =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      obtain ⟨_,pre,post⟩ := ih eq
      exact ⟨_,.one h call ok pre,post⟩

theorem block (next : Route.Children ps d sub) (h : Tracked root f)
    (ran : Drive.runOps tick (step ps d) ops f = .ok g) :
    Walk ps d sub root f ops g := by
  unfold Drive.runOps at ran
  induction ops generalizing f with
  | nil => simp at ran; cases ran; exact .nil h
  | cons op ops ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨m,one,more⟩ := bind_ok ran
    obtain ⟨x,budget,ok⟩ := bind_ok one
    have ht := h.clock budget
    obtain ⟨route,keep⟩ := inspect_step op ht next
    exact .clock h budget (.one ht route ok (ih (keep m ok) more))

private theorem condition {c} (next : Route.Children ps d sub) (h : Tracked root f)
    (ran : Drive.testCond tick popCond (step ps d) ops f = .ok (c,g)) :
    Walk ps d sub root f ops g := by
  unfold Drive.testCond at ran
  obtain ⟨x,clock,rest⟩ := bind_ok ran
  obtain ⟨_,ops,cond⟩ := bind_ok rest
  have w := block next (h.clock clock) ops
  apply Walk.clock h clock
  simpa using w.append (.test w.last cond (.nil (w.last.test cond)))

theorem visit (next : Route.Children ps d sub) (h : Tracked root f)
    (actual : Drive.Visit tick popCond (step ps d) code f g ops exit) :
    Walk ps d sub root f ops g := by
  induction actual with
  | block ok => exact block next h ok
  | exit => exact .nil h
  | next t _ u _ left right =>
    have w := left (h.clock t)
    exact .clock h t (w.append (.clock w.last u (right (w.last.clock u))))
  | skip t _ ih => exact .clock h t (ih (h.clock t))
  | left c t _ ih | right c t _ ih =>
    have test := h.test c
    exact .test h c (.clock test t (ih (test.clock t)))
  | done c => exact condition next h c
  | stop c t _ ih | ret c t _ ih =>
    have w := condition next h c
    exact w.append (.clock w.last t (ih (w.last.clock t)))
  | again c t _ _ _ first rest =>
    have w := condition next h c
    have b := w.append (.clock w.last t (first (w.last.clock t)))
    exact b.append (rest b.last)

theorem trace (next : Route.Children ps d sub) (h : Tracked root f)
    (actual : Drive.Trace tick popCond (step ps d) code f g ops exit) :
    Walk ps d sub root f ops g := by
  obtain ⟨x,t,run⟩ := actual
  exact .clock h t (visit next (h.clock t) run)

private theorem cut (next : Route.Children ps d sub) (h : Tracked root f)
    (fail : Drive.BlockFailure tick (step ps d) ops f xs e)
    (place : ∀ op, (xs ++ [op]) <+: ops → ExecutionPrefix code (xs ++ [op])) :
    ∃ last, Walk ps d sub root f xs last ∧ Stop ps d sub last code xs e := by
  obtain ⟨op,tail,m,eq,ok,bad⟩ := fail
  have w := block next h ok
  cases clk : tick m with
  | error err =>
    rw [clk] at bad
    cases bad
    exact ⟨_,w,.clock clk⟩
  | ok g =>
    rw [clk] at bad
    have track := w.last.clock clk
    refine ⟨g,?_,.op (place op ⟨tail,by simp [eq]⟩) (inspect_step op track next).1 bad⟩
    simpa using w.append (.clock w.last clk (.nil track))

theorem failure {start n} (next : Route.Children ps d sub) (h : Tracked root f)
    (fail : Drive.Failure tick popCond (step ps d) start n code f xs e) :
    ∃ last, Walk ps d sub root f xs last ∧ Stop ps d sub last code xs e := by
  induction fail with
  | tickFail err | testTick err => exact ⟨_,.nil h,.clock err⟩
  | limit => exact ⟨_,.nil h,.limit⟩
  | enter t _ ih =>
    obtain ⟨_,w,stop⟩ := ih (h.clock t)
    exact ⟨_,.clock h t w,stop⟩
  | block err => exact cut next h err (fun _ pre => .block pre)
  | first _ ih =>
    obtain ⟨_,w,stop⟩ := ih h
    exact ⟨_,w,stop.place (fun _ pre => .first pre)⟩
  | next _ hit _ ih =>
    have w := trace next h hit
    obtain ⟨_,v,stop⟩ := ih w.last
    obtain ⟨_,_,path⟩ := hit
    exact ⟨_,w.append v,stop.place (fun _ pre => by rw [List.append_assoc]; exact .next path.path pre)⟩
  | pop err => exact ⟨_,.nil h,.test err⟩
  | branch c _ ih =>
    obtain ⟨_,w,stop⟩ := ih (h.test c)
    exact ⟨_,.test h c w,stop.place (fun _ pre => by split at pre; exact .left pre; exact .right pre)⟩
  | testOps t err =>
    obtain ⟨_,w,stop⟩ := cut next (h.clock t) err (fun _ pre => .test pre)
    exact ⟨_,.clock h t w,stop⟩
  | testPop t hit err =>
    exact ⟨_,.clock h t (block next (h.clock t) hit),.test err⟩
  | body c _ ih =>
    have w := condition next h c
    obtain ⟨_,v,stop⟩ := ih w.last
    exact ⟨_,w.append v,stop.place (fun _ pre => by rw [List.append_assoc]; exact .body pre)⟩
  | again c _ body back _ ih =>
    have w := condition next h c
    have b := w.append (trace next w.last body)
    obtain ⟨_,v,stop⟩ := ih b.last
    obtain ⟨_,_,path⟩ := body
    exact ⟨_,b.append v,stop.place (fun _ pre => by rw [List.append_assoc]; exact .again back path.path pre)⟩

end Walk
end Accord.Run
