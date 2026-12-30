import Accord.Proof.OperandSafetyFacts
import Accord.Proof.ExecutionPath

/-! 循环内用于创建和写入资源的局部标量，可以来自上一轮。
    轮首不继承临时栈或固定堆的初始状态。 -/
namespace Accord.Run.Entry.Operand.Call
open Accord.OperandSafety.Calls Physical

variable {ps : Array Procedure} {t : Table} {s : Row} {f g : Frame}
    {test xs : List Op} {body c : Code} {out : Option Exit}

private theorem preview_post {post} (kept : preview ps t s c = some post) :
    post = (scan ps t s c).post := by
  induction c generalizing s post with
  | block =>
    rw [preview] at kept
    exact (Option.some.inj kept).symm
  | seq a b left right =>
    rw [preview] at kept
    obtain ⟨mid,yes,more⟩ := Option.bind_eq_some_iff.mp kept
    obtain rfl := left yes
    rw [scan]
    exact right more
  | branch a b left right =>
    rw [preview] at kept
    obtain ⟨l,yes,more⟩ := Option.bind_eq_some_iff.mp kept
    obtain ⟨r,no,done⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl := left yes
    obtain rfl := right no
    rw [scan]
    exact (Option.some.inj done).symm
  | exit d => cases d <;> simp [preview,scan] at kept ⊢; exact kept.symm
  | loop => simp [preview] at kept

private theorem preview_exit {xs} (path : ExecutionPath c xs out)
    {post} (kept : preview ps t s c = some post) :
    out = none ∨ out = some .returned := by
  induction path generalizing s post with
  | block => exact .inl rfl
  | @exit d => cases d <;> simp [preview] at kept ⊢
  | next _ _ _ right =>
    rw [preview] at kept
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp kept
    exact right tail
  | skip _ left | left _ left =>
    rw [preview] at kept
    obtain ⟨_,yes,_⟩ := Option.bind_eq_some_iff.mp kept
    exact left yes
  | right _ right =>
    rw [preview] at kept
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp kept
    obtain ⟨_,no,_⟩ := Option.bind_eq_some_iff.mp more
    exact right no
  | _ => simp [preview] at kept

theorem local_only {vs : Names} {fresh : Bool} (vars : Locals ps t vs f) (safe : fresh → f.bundle = none) :
    Matches ps t {vars := vs, fresh} f :=
  ⟨nil,vars,by simp,trivial,by simp [Active.Knows],by simp,safe⟩

theorem Matches.headerStart (h : Matches ps t s f) (test : List Op) (body : Code) :
    Matches ps t (header ps t s test body) f := by
  unfold header
  dsimp only
  split
  · exact local_only h.vars (by simp)
  exact local_only (by simp [Locals]) (by simp)

theorem header_again (ps : Array Procedure) (t : Table) (s : Row) (test : List Op) (body : Code) :
    header ps t (header ps t s test body) test body = header ps t s test body := by
  unfold header
  dsimp only
  split
  · rfl
  split <;> rfl

private theorem restore {vs : Names} {last : Option Row} {u : Row}
    (preserved : retains vs last) (eq : last = some u) (fit : Matches ps t u f) :
    Matches ps t {vars := vs} f := by
  refine local_only ?_ (by simp)
  subst last
  intro i m mem
  exact fit.vars (List.contains_iff_mem.mp (List.all_eq_true.mp
    (show vs.all u.vars.contains = true from preserved) (i,m) mem))

theorem headerTest {u : Row}
    (endAt : (block ps t (header ps t s test body) test).post = some u)
    (fit : Matches ps t u f) (same : g.vars = f.vars) :
    Matches ps t (header ps t s test body) g := by
  unfold header at endAt ⊢
  dsimp only at endAt ⊢
  split at endAt
  · rename_i yes
    rw [ite_eq_left yes]
    have h := restore (Bool.and_eq_true_iff.mp yes).1 endAt fit
    refine local_only ?_ (by simp)
    intro i m mem v atVar
    rw [same] at atVar
    exact h.vars mem atVar
  rename_i no
  rw [ite_eq_right no]
  exact local_only (by simp [Locals]) (by simp)

theorem headerBack (ran : ExecutionPath body xs out) (back : out ≠ some .returned)
    (again : out = none → ∃ u, (scan ps t (header ps t s test body) body).post = some u ∧
      Matches ps t u g) : Matches ps t (header ps t s test body) g := by
  unfold header at again ⊢
  dsimp only at again ⊢
  split at again
  · rename_i yes
    rw [ite_eq_left yes]
    have recurs := (Bool.and_eq_true_iff.mp yes).2
    rw [Option.any_eq_true] at recurs
    obtain ⟨last,ok,keep⟩ := recurs
    obtain ⟨_,eq,fit⟩ := again ((preview_exit ran ok).resolve_right back)
    exact restore keep ((preview_post ok).trans eq) fit
  rename_i no
  rw [ite_eq_right no]
  exact local_only (by simp [Locals]) (by simp)

end Accord.Run.Entry.Operand.Call
