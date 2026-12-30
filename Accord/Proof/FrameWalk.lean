import Accord.Proof.InputHeight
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

/-- 步骤前的实际控制路径。单看扁平前缀无法分辨条件取值，
    例如空的左臂和空的右臂都不产生任何资源事件。 -/
inductive Before (ps : Array Procedure) (d : Nat) : Code → Frame → Op → Frame → Prop where
  | clock : tick f = .ok g → Before ps d c g op m → Before ps d c f op m
  | block : ops = xs ++ op :: tail → Drive.runOps tick (step ps d) xs f = .ok g →
      tick g = .ok m → Before ps d (.block ops) f op m
  | first : Before ps d a f op m → Before ps d (.seq a b) f op m
  | next : Drive.Trace tick popCond (step ps d) a f g xs none →
      Before ps d b g op m → Before ps d (.seq a b) f op m
  | branch : popCond f = .ok (c,g) → Before ps d (if c then a else b) g op m →
      Before ps d (.branch a b) f op m
  | test : tick f = .ok g → Before ps d (.block ops) g op m →
      Before ps d (.loop ops b) f op m
  | body : Drive.testCond tick popCond (step ps d) ops f = .ok (true,g) →
      Before ps d b g op m → Before ps d (.loop ops b) f op m
  | again : Drive.testCond tick popCond (step ps d) ops f = .ok (true,g) →
      Drive.Trace tick popCond (step ps d) b g h xs out → (out = none ∨ out = some .again) →
      Before ps d (.loop ops b) h op m → Before ps d (.loop ops b) f op m

/-- 失败的指令不计入已完成序列，但必须真的能紧跟该前缀。
    子帧可能在这条调用中已经执行，所以还要取得这条指令的静态检查。 -/
inductive Stop (ps : Array Procedure) (d : Nat) (sub : ChildProof) (entry f : Frame)
    (code : Code) (xs : List Op) : String → Prop where
  | clock : tick f = .error e → Stop ps d sub entry f code xs e
  | test : popCond f = .error e → Stop ps d sub entry f code xs e
  | limit : Stop ps d sub entry f code xs "LIMIT: 超出解释步数"
  | op : ExecutionPrefix code (xs ++ [op]) → CallStack.need op ≤ f.stack.length →
      Route ps d sub f op → step ps d f op = .error e →
      Before ps d code entry op f → Stop ps d sub entry f code xs e

variable {ps : Array Procedure} {d : Nat} {sub : ChildProof} {root f g m : Frame}
  {ops xs ys : List Op} {code : Code} {exit : Option Exit} {e : String}

theorem Stop.place {outer ys entry start} (stop : Stop ps d sub entry f code xs e)
    (put : ∀ op, ExecutionPrefix code (xs ++ [op]) → ExecutionPrefix outer (ys ++ [op]))
    (lift : ∀ op, Before ps d code entry op f → Before ps d outer start op f) :
    Stop ps d sub start f outer ys e := by
  cases stop with
  | clock err => exact .clock err
  | test err => exact .test err
  | limit => exact .limit
  | op pre size call err atOp => exact .op (put _ pre) size call err (lift _ atOp)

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

theorem condition {c} (next : Route.Children ps d sub) (h : Tracked root f)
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

-- 确切的执行路径包含隐式的条件消费。提前退出时不再进入顺序后段。
private theorem visit_size {n k} (next : Route.Children ps d sub) (h : Tracked root f)
    (actual : Drive.Visit tick popCond (step ps d) code f g ops exit)
    (le : n ≤ f.stack.length) (pass : CallStack.scan n code = some k)
    (forward : exit = none) : k ≤ g.stack.length := by
  induction actual generalizing n k with
  | block ok => exact (Entry.done next h ok le pass).2
  | exit | skip => contradiction
  | next t left u _ ih jh =>
    obtain ⟨m,a,b⟩ := Entry.seq_sizes pass
    have start := h.clock t
    have mid := (visit next start left).last
    refine jh (mid.clock u) ?_ b forward
    rw [Entry.tick_size u]
    exact ih start (by rw [Entry.tick_size t]; exact le) a rfl
  | left c t _ ih =>
    obtain ⟨_,_,a,_,rfl⟩ := Entry.branch_sizes pass
    refine Nat.le_trans (Nat.min_le_left ..) (ih ((h.test c).clock t) ?_ a forward)
    rw [Entry.tick_size t]
    exact Entry.pop_size c le
  | right c t _ ih =>
    obtain ⟨_,_,_,b,rfl⟩ := Entry.branch_sizes pass
    refine Nat.le_trans (Nat.min_le_right ..) (ih ((h.test c).clock t) ?_ b forward)
    rw [Entry.tick_size t]
    exact Entry.pop_size c le
  | done | stop | ret | again =>
    obtain ⟨_,_,_,_,rfl⟩ := Entry.loop_sizes pass
    exact Nat.zero_le _

/-- 调用点弹出的所有普通实参已经在栈中，也包括闭包应用的目标。
    条件仅约束调用和捕获，不对普通表达式的值种类作推断。 -/
theorem arguments {n k op} (next : Route.Children ps d sub) (h : Tracked root f)
    (here : Before ps d code f op g)
    (level : n ≤ f.stack.length) (pass : CallStack.scan n code = some k) :
    CallStack.need op ≤ g.stack.length := by
  induction here generalizing n k with
  | clock t _ ih => exact ih (h.clock t) (by rw [Entry.tick_size t]; exact level) pass
  | block eq run t =>
    rw [eq,CallStack.scan] at pass
    obtain ⟨_,_,enough,last⟩ := Entry.block_size next h run level pass
    rw [CallStack.block] at last
    split at last
    · rw [Entry.tick_size t]
      exact Nat.le_trans (by assumption) enough
    contradiction
  | first _ ih => exact ih h level (Entry.seq_sizes pass).choose_spec.1
  | next hit _ ih =>
    obtain ⟨_,left,right⟩ := Entry.seq_sizes pass
    obtain ⟨_,t,actual⟩ := hit
    have start := h.clock t
    have mid := (visit next start actual).last
    exact ih mid (visit_size next start actual (by rw [Entry.tick_size t]; exact level) left rfl) right
  | branch b _ ih =>
    obtain ⟨_,_,a,b',_⟩ := Entry.branch_sizes pass
    split at ih
    · exact ih (h.test b) (Entry.pop_size b level) a
    · exact ih (h.test b) (Entry.pop_size b level) b'
  | test t _ ih =>
    obtain ⟨_,_,test,_,_⟩ := Entry.loop_sizes pass
    exact ih (h.clock t) (Nat.zero_le _) test
  | body cond _ ih =>
    obtain ⟨_,_,test,body,_⟩ := Entry.loop_sizes pass
    exact ih (condition next h cond).last (Entry.condition_size next h cond test) body
  | again cond body _ _ ih =>
    obtain ⟨_,_,test,b,_⟩ := Entry.loop_sizes pass
    have mid := (trace next (condition next h cond).last body).last
    exact ih mid (Nat.zero_le _) (by
      rw [CallStack.scan]
      simp only [bind,Option.bind_eq_some_iff]
      exact ⟨_,test,_,b,rfl⟩ : CallStack.scan 0 _ = some 0)

private theorem cut {n k} (next : Route.Children ps d sub) (h : Tracked root f)
    (fail : Drive.BlockFailure tick (step ps d) ops f xs e)
    (level : n ≤ f.stack.length) (pass : CallStack.block n ops = some k) :
    ∃ last, Walk ps d sub root f xs last ∧ Stop ps d sub f last (.block ops) xs e := by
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
    rw [eq] at pass
    obtain ⟨_,_,enough,last⟩ := Entry.block_size next h ok level pass
    rw [CallStack.block] at last
    split at last
    · have size : CallStack.need op ≤ g.stack.length :=
        by rw [Entry.tick_size clk]; exact Nat.le_trans (by assumption) enough
      refine ⟨g,?_,.op (.block ⟨tail,by simp [eq]⟩) size (inspect_step op track next).1 bad
        (.block eq ok clk)⟩
      simpa using w.append (.clock w.last clk (.nil track))
    contradiction

theorem failure {start n level endLevel} (next : Route.Children ps d sub) (h : Tracked root f)
    (fail : Drive.Failure tick popCond (step ps d) start n code f xs e)
    (size : level ≤ f.stack.length) (pass : CallStack.scan level code = some endLevel) :
    ∃ last, Walk ps d sub root f xs last ∧ Stop ps d sub f last code xs e := by
  induction fail generalizing level endLevel with
  | tickFail err | testTick err => exact ⟨_,.nil h,.clock err⟩
  | limit => exact ⟨_,.nil h,.limit⟩
  | enter t _ ih =>
    obtain ⟨_,w,stop⟩ := ih (h.clock t) (by rw [Entry.tick_size t]; exact size) pass
    exact ⟨_,.clock h t w,stop.place (fun _ p => p) (fun _ e => .clock t e)⟩
  | block err => exact cut next h err size pass
  | first _ ih =>
    obtain ⟨_,left,_⟩ := Entry.seq_sizes pass
    obtain ⟨_,w,stop⟩ := ih h size left
    exact ⟨_,w,stop.place (fun _ pre => .first pre) (fun _ e => .first e)⟩
  | next _ hit _ ih =>
    have w := trace next h hit
    have visit := hit
    obtain ⟨_,a,b⟩ := Entry.seq_sizes pass
    obtain ⟨_,t,path⟩ := hit
    have mid := visit_size next (h.clock t) path (by rw [Entry.tick_size t]; exact size) a rfl
    obtain ⟨_,v,stop⟩ := ih w.last mid b
    exact ⟨_,w.append v,stop.place (fun _ pre => by rw [List.append_assoc]; exact .next path.path pre)
      (fun _ e => .next visit e)⟩
  | pop err => exact ⟨_,.nil h,.test err⟩
  | branch c _ ih =>
    obtain ⟨_,_,a,b,_⟩ := Entry.branch_sizes pass
    have side := Entry.pop_size c size
    split at ih <;> rename_i sideTaken
    · obtain ⟨_,w,stop⟩ := ih (h.test c) side a
      exact ⟨_,.test h c w,stop.place (fun _ pre => .left pre) (fun _ e => .branch c (by simpa [sideTaken] using e))⟩
    · obtain ⟨_,w,stop⟩ := ih (h.test c) side b
      exact ⟨_,.test h c w,stop.place (fun _ pre => .right pre) (fun _ e => .branch c (by simpa [sideTaken] using e))⟩
  | testOps t err =>
    obtain ⟨_,_,test,_,_⟩ := Entry.loop_sizes pass
    obtain ⟨_,w,stop⟩ := cut next (h.clock t) err (Nat.zero_le _) test
    exact ⟨_,.clock h t w,stop.place (fun _ pre => by cases pre; exact .test (by assumption))
      (fun _ e => .test t e)⟩
  | testPop t hit err =>
    exact ⟨_,.clock h t (block next (h.clock t) hit),.test err⟩
  | body c _ ih =>
    have w := condition next h c
    obtain ⟨_,_,test,body,_⟩ := Entry.loop_sizes pass
    obtain ⟨_,v,stop⟩ := ih w.last (Entry.condition_size next h c test) body
    exact ⟨_,w.append v,stop.place (fun _ pre => by rw [List.append_assoc]; exact .body pre)
      (fun _ e => .body c e)⟩
  | again c _ body back _ ih =>
    have w := condition next h c
    have b := w.append (trace next w.last body)
    obtain ⟨_,_,a,r,_⟩ := Entry.loop_sizes pass
    obtain ⟨_,v,stop⟩ := ih b.last (Nat.zero_le _) (by
      rw [CallStack.scan]
      simp only [bind,Option.bind_eq_some_iff]
      exact ⟨_,a,_,r,rfl⟩ : CallStack.scan 0 _ = some 0)
    have visit := body
    obtain ⟨_,_,path⟩ := body
    exact ⟨_,b.append v,stop.place (fun _ pre => by rw [List.append_assoc]; exact .again back path.path pre)
      (fun _ e => .again c visit back e)⟩

end Walk
end Accord.Run
