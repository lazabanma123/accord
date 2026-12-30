import Accord.Proof.BeforeWalk

/-! 从驱动器的实际执行逐个恢复 Before。即使同一条指令反复出现在
    循环里，也能按出现位置选中执行它的那一帧。 -/
namespace Accord.Run.Safety
open Acceptance Physical

/-- 时钟、分支弹栈和实指令按原顺序排列。每个实指令保存到达它的控制流。 -/
inductive History (ps : Array Procedure) (d : Nat) (atOp : Op → Frame → Prop) :
    Frame → List Op → Frame → Prop where
  | nil : History ps d atOp f [] f
  | clock : tick f = .ok g → History ps d atOp g xs h → History ps d atOp f xs h
  | test : popCond f = .ok (b,g) → History ps d atOp g xs h → History ps d atOp f xs h
  | one : atOp op f → step ps d f op = .ok g → History ps d atOp g xs h →
      History ps d atOp f (op :: xs) h

namespace History

variable {ps : Array Procedure} {d : Nat} {f g h m : Frame} {c : Code}
    {ops xs ys : List Op} {op : Op} {out : Option Exit} {err : String}

variable {q r : Op → Frame → Prop}

theorem lift (w : History ps d q f xs g)
    (put : ∀ ⦃op f⦄, q op f → r op f) : History ps d r f xs g := by
  induction w with
  | nil => exact .nil
  | clock t _ ih => exact .clock t ih
  | test t _ ih => exact .test t ih
  | one a ok _ ih => exact .one (put a) ok ih

theorem append (a : History ps d q f xs g) (b : History ps d q g ys h) :
    History ps d q f (xs ++ ys) h := by
  induction a with
  | nil => exact b
  | clock t _ ih => exact .clock t (ih b)
  | test t _ ih => exact .test t (ih b)
  | one p ok _ ih => exact .one p ok (ih b)

theorem split (w : History ps d q f ops g) (eq : ops = xs ++ op :: ys) :
    ∃ a b, History ps d q f xs a ∧ q op a ∧ step ps d a op = .ok b ∧ History ps d q b ys g := by
  induction w generalizing xs with
  | nil => simp at eq
  | clock t _ ih =>
    obtain ⟨a,b,left,p,s,right⟩ := ih eq
    exact ⟨a,b,.clock t left,p,s,right⟩
  | test t _ ih =>
    obtain ⟨a,b,left,p,s,right⟩ := ih eq
    exact ⟨a,b,.test t left,p,s,right⟩
  | one p ok w ih =>
    cases xs with
    | nil => cases eq; exact ⟨_,_,.nil,p,ok,w⟩
    | cons x xs =>
      cases List.cons.inj eq |>.1
      obtain ⟨a,b,left,r,s,right⟩ := ih (List.cons.inj eq).2
      exact ⟨a,b,.one p ok left,r,s,right⟩

private theorem block' (hit : Drive.runOps tick (step ps d) xs f = .ok g)
    (more : ∀ ⦃pre op post m a⦄, xs = pre ++ op :: post →
      Drive.runOps tick (step ps d) pre f = .ok m → tick m = .ok a → q op a) :
    History ps d q f xs g := by
  unfold Drive.runOps at *
  induction xs generalizing f with
  | nil => simp at hit; cases hit; exact .nil
  | cons op xs ih =>
    rw [List.foldlM_cons] at hit
    obtain ⟨m,one,tail⟩ := bind_ok hit
    obtain ⟨a,t,ok⟩ := bind_ok one
    refine .clock t (.one (more (pre := []) (post := xs) rfl rfl t) ok (ih tail ?_))
    intro pre x post b e eq run clk
    refine more (pre := op :: pre) (post := post) (by simp [eq]) ?_ clk
    rw [List.foldlM_cons,one]
    exact run

theorem block (hit : Drive.runOps tick (step ps d) xs f = .ok g) (pre : xs <+: ops) :
    History ps d (Before ps d (.block ops) f) f xs g := by
  obtain ⟨tail,rfl⟩ := pre
  apply block' hit
  intro front x rest m a eq run clk
  exact .block (xs := front) (tail := rest ++ tail) (by simp [eq]) run clk

theorem condition {b body} (ok : Drive.testCond tick popCond (step ps d) ops f = .ok (b,g)) :
    History ps d (Before ps d (.loop ops body) f) f ops g := by
  unfold Drive.testCond at ok
  obtain ⟨_,t,rest⟩ := bind_ok ok
  obtain ⟨_,run,pop⟩ := bind_ok rest
  have w := block run (List.prefix_refl _)
  refine .clock t ?_
  simpa using (w.lift (r := Before ps d (.loop ops body) f) (fun _ _ e => .test t e)).append
    (.test pop .nil)

theorem visit (run : Drive.Visit tick popCond (step ps d) c f g ops out) :
    History ps d (Before ps d c f) f ops g := by
  induction run with
  | block ok => exact block ok (List.prefix_refl _)
  | exit => exact .nil
  | next t a u _ ih jh =>
    apply History.clock t
    refine append (ih.lift (fun _ _ e => .first (.clock t e))) (.clock u ?_)
    exact jh.lift (fun _ _ e => .next ⟨_,t,a⟩ (.clock u e))
  | skip t _ ih => exact .clock t (ih.lift fun _ _ e => .first (.clock t e))
  | left b t _ ih => exact .test b (.clock t (ih.lift fun _ _ e => .branch b (.clock t e)))
  | right b t _ ih => exact .test b (.clock t (ih.lift fun _ _ e => .branch b (.clock t e)))
  | done ok => exact condition ok
  | stop b t _ ih | ret b t _ ih =>
    exact append (condition b) (.clock t (ih.lift fun _ _ e => .body b (.clock t e)))
  | again b t body back _ ih jh =>
    refine append (append (condition b) (.clock t (ih.lift fun _ _ e => .body b (.clock t e)))) ?_
    exact jh.lift fun _ _ e => .again b ⟨_,t,body⟩ back e

theorem trace (hit : Drive.Trace tick popCond (step ps d) c f g ops out) :
    History ps d (Before ps d c f) f ops g := by
  obtain ⟨_,t,run⟩ := hit
  exact .clock t ((visit run).lift fun _ _ e => .clock t e)

/-- 失败指令没有计入完成的操作。扣步或条件本身的失败也有独立停点。 -/
def Cut (ps : Array Procedure) (d : Nat) (q : Op → Frame → Prop) (f : Frame) (err : String) :=
  tick f = .error err ∨ popCond f = .error err ∨ err = "LIMIT: 超出解释步数" ∨
    ∃ op, q op f ∧ step ps d f op = .error err

theorem Cut.lift (cut : Cut ps d q f err) (put : ∀ ⦃op f⦄, q op f → r op f) :
    Cut ps d r f err := by
  rcases cut with t | b | e | ⟨op,here,bad⟩
  · exact .inl t
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl e))
  exact .inr (.inr (.inr ⟨op,put here,bad⟩))

private theorem stopped (fail : Drive.BlockFailure tick (step ps d) ops f xs err) :
    ∃ last, History ps d (Before ps d (.block ops) f) f xs last ∧
      Cut ps d (Before ps d (.block ops) f) last err := by
  obtain ⟨op,tail,m,eq,run,bad⟩ := fail
  have w := block run (ops := ops) (by rw [eq]; exact List.prefix_append _ _)
  cases t : tick m with
  | error e =>
    rw [t] at bad
    cases bad
    exact ⟨m,w,.inl t⟩
  | ok a =>
    rw [t] at bad
    exact ⟨a,by simpa using w.append (.clock t .nil),
      .inr (.inr (.inr ⟨op,.block eq run t,bad⟩))⟩

theorem failure {start n} (fail : Drive.Failure tick popCond (step ps d) start n c f xs err) :
    ∃ last, History ps d (Before ps d c f) f xs last ∧ Cut ps d (Before ps d c f) last err := by
  induction fail with
  | tickFail e | testTick e => exact ⟨_,.nil,.inl e⟩
  | pop e => exact ⟨_,.nil,.inr (.inl e)⟩
  | limit => exact ⟨_,.nil,.inr (.inr (.inl rfl))⟩
  | enter t _ ih =>
    obtain ⟨_,w,cut⟩ := ih
    exact ⟨_,.clock t (w.lift fun _ _ e => .clock t e),cut.lift fun _ _ e => .clock t e⟩
  | block e => exact stopped e
  | first _ ih =>
    obtain ⟨_,w,cut⟩ := ih
    exact ⟨_,w.lift fun _ _ e => .first e,cut.lift fun _ _ e => .first e⟩
  | next _ hit _ ih =>
    obtain ⟨_,w,cut⟩ := ih
    exact ⟨_,append ((trace hit).lift fun _ _ e => .first e) (w.lift fun _ _ e => .next hit e),
      cut.lift fun _ _ e => .next hit e⟩
  | branch b _ ih =>
    obtain ⟨_,w,cut⟩ := ih
    exact ⟨_,.test b (w.lift fun _ _ e => .branch b e),cut.lift fun _ _ e => .branch b e⟩
  | testOps t e =>
    obtain ⟨_,w,cut⟩ := stopped e
    exact ⟨_,.clock t (w.lift fun _ _ e => .test t e),cut.lift fun _ _ e => .test t e⟩
  | testPop t hit bad =>
    exact ⟨_,.clock t ((block hit (List.prefix_refl _)).lift fun _ _ e => .test t e),
      .inr (.inl bad)⟩
  | body b _ ih =>
    obtain ⟨_,w,cut⟩ := ih
    exact ⟨_,append (condition b) (w.lift fun _ _ e => .body b e),cut.lift fun _ _ e => .body b e⟩
  | again b _ body back _ ih =>
    obtain ⟨_,w,cut⟩ := ih
    exact ⟨_,append (append (condition b) ((trace body).lift fun _ _ e => .body b e))
      (w.lift fun _ _ e => .again b body back e),cut.lift fun _ _ e => .again b body back e⟩

end History
end Accord.Run.Safety
