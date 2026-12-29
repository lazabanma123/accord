import SHITalgebra.Derived.L1.L1StaticWindowFlow

/-! 在闭合程序入口组合整槽、布局窗口与动态输入的静态判定。 -/
namespace SHITalgebra.L1.Metadata.Static
open Owner Unified
open E.Capability (Key)
open Unwind (Piece)

variable {host : List Key} {ds : List Decl} {fs : List Family} {a : Piece}

private theorem loopCheck {t : Tree} (ok : (profile a).any Span.valid)
    (parsed : parse a.bytes a.code = some t) : (span t).valid = true := by
  apply (conservative a.bytes t).valid
  simpa [profile,parsed] using ok

open Dispatch (Cases)
open Unwind (Handler)
variable {hs : Cases Handler} {body : Body} {child : List Key}

-- none 表示未覆盖，不能当作拒绝。普通创建的布局冲突仍可交回原检查器。
def decideBody (host : List Key) (hs : Cases Handler) (ds : List Decl)
    (fs : List Family) (b : Body) : Option Bool :=
  if authorized host fs b then
    match Unified.lower host hs b with
    | none => some false
    | some raw =>
      if hasWindow raw.bytes && Physical.readyFor host ds fs b raw then
        some (Physical.audit host (.families ds fs) raw)
      else if eligible host ds fs raw then some true else none
  else some false

theorem same_decision (host : List Key) (hs : Cases Handler) (ds : List Decl)
    (fs : List Family) (b : Body) :
    decideBody host hs ds fs b = decideBody host hs ds fs b.eraseInputs := by
  unfold decideBody
  rw [authorized_static]
  split
  case isFalse => rfl
  have rel := input_shape host hs b
  generalize hx : Unified.lower host hs b = x, hy : Unified.lower host hs b.eraseInputs = y at rel ⊢
  cases rel with
  | none => rfl
  | some shape =>
    simp only [eligible_same shape,← Physical.windows_same shape,← Physical.readyFor_same b shape]
    split
    · rename_i gate
      exact congrArg some (Physical.audit_flow (Bool.and_eq_true_iff.mp gate).2 shape hx hy)
    · rfl

private theorem body_exact {verdict : Bool}
    (answer : decideBody host hs ds fs body = some verdict) :
    (Fragment.lower host hs (.dynamic ds fs body)).isSome = verdict := by
  unfold decideBody at answer
  split at answer
  · rename_i auth
    cases base : Unified.lower host hs body with
    | none =>
      rw [base] at answer
      cases answer
      simp [Fragment.lower,Fragment.base,auth,base,guard]
    | some raw =>
      rw [base] at answer
      dsimp only at answer
      split at answer
      · rename_i gate
        cases answer
        exact Physical.audit_exact auth base (Bool.and_eq_true_iff.mp gate).1
      split at answer
      · rename_i eligibleBody
        cases answer
        obtain ⟨licensedBody,loops⟩ := Bool.and_eq_true_iff.mp eligibleBody
        obtain ⟨q,pass,consistent⟩ :=
          attach (Unified.checked base) (Bool.and_eq_true_iff.mp licensedBody).2
            (fun _ parsed => loopCheck loops parsed)
        simp [Fragment.lower,Fragment.base,auth,base,guard,pass,consistent]
      · contradiction
  · rename_i auth
    cases answer
    simp only [Fragment.lower,Fragment.base,guard,ite_eq_right auth]
    rfl

private theorem part_some (u : Unified.Fragment) :
    (Program.lower host child hs (.part u)).isSome = (u.lower host hs).isSome := by
  unfold Program.lower
  cases u.lower host hs <;> rfl

theorem body_independent (known : (decideBody host hs ds fs body.eraseInputs).isSome = true) :
    (Program.lower host child hs (.part (.dynamic ds fs body))).isSome =
    (Program.lower host child hs (.part (.dynamic ds fs body.eraseInputs))).isSome := by
  obtain ⟨v,ok⟩ := Option.isSome_iff_exists.mp known
  have original := body_exact ((same_decision host hs ds fs body).trans ok)
  have erased := body_exact ok
  rw [part_some,part_some,original,erased]

-- 仅替换 dynamic 片段。逐槽清单与显式任务脚本保留原输入。
def projectInputs : Program → Program
  | .part (.dynamic ds fs b) => .part (.dynamic ds fs b.eraseInputs)
  | .part u => .part u
  | .seq l r => .seq (projectInputs l) (projectInputs r)
  | .jobs d s l r => .jobs d s (projectInputs l) (projectInputs r)

def decideProgram (host child : List Key) (hs : Cases Handler) : Program → Option Bool
  | .part (.dynamic ds fs b) => decideBody host hs ds fs b.eraseInputs
  | .part u => some (u.lower host hs).isSome
  | .seq l r => do
    let x ← decideProgram host child hs l
    let y ← decideProgram host child hs r
    return x && y
  | .jobs d s l r => do
    if (TaskContracts.prepare host child d s).isNone then return false
    let x ← decideProgram host child hs l
    let y ← decideProgram host child hs r
    return x && y

variable {src : Program} {v : Bool}

theorem exact_result (ans : decideProgram host child hs src = some v) :
    (src.lower host child hs).isSome = v ∧
    ((projectInputs src).lower host child hs).isSome = v := by
  induction src generalizing v with
  | part u =>
    cases u with
    | dynamic ds fs b =>
      change decideBody host hs ds fs b.eraseInputs = some v at ans
      rw [projectInputs,part_some,part_some]
      exact ⟨body_exact ((same_decision ..).trans ans),body_exact ans⟩
    | _ => simp only [projectInputs,part_some]; cases ans; exact ⟨rfl,rfl⟩
  | seq l r ih jh =>
    obtain ⟨x,a,more⟩ := Option.bind_eq_some_iff.mp ans
    obtain ⟨y,b,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨la,lb⟩ := ih a
    obtain ⟨ra,rb⟩ := jh b
    rw [projectInputs,Program.lower,Program.lower]
    constructor
    · rw [← la,← ra]
      cases l.lower host child hs <;> cases r.lower host child hs <;> rfl
    · rw [← lb,← rb]
      cases (projectInputs l).lower host child hs <;> cases (projectInputs r).lower host child hs <;> rfl
  | jobs d s l r ih jh =>
    rw [decideProgram] at ans
    rw [projectInputs,Program.lower,Program.lower]
    cases prep : TaskContracts.prepare host child d s with
    | none => rw [prep] at ans; cases ans; exact ⟨rfl,rfl⟩
    | some plan =>
      rw [prep] at ans
      simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte] at ans
      obtain ⟨x,a,more⟩ := Option.bind_eq_some_iff.mp ans
      obtain ⟨y,b,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨la,lb⟩ := ih a
      obtain ⟨ra,rb⟩ := jh b
      constructor
      · rw [← la,← ra]
        cases l.lower host child hs <;> cases r.lower host child hs <;> rfl
      · rw [← lb,← rb]
        cases (projectInputs l).lower host child hs <;> cases (projectInputs r).lower host child hs <;> rfl

theorem input_independent (known : (decideProgram host child hs src).isSome = true) :
    (src.lower host child hs).isSome = ((projectInputs src).lower host child hs).isSome := by
  obtain ⟨_,ans⟩ := Option.isSome_iff_exists.mp known
  exact (exact_result ans).1.trans (exact_result ans).2.symm

-- 未覆盖时保留完整原判定。静态结果只替代判定，不替代实际执行计划。
def accepts (host child : List Key) (hs : Cases Handler) (src : Program) :=
  match decideProgram host child hs src with
  | some result => result
  | none => (src.lower host child hs).isSome

theorem accepts_iff : accepts host child hs src = true ↔
    ∃ out, src.lower host child hs = some out := by
  unfold accepts
  cases h : decideProgram host child hs src with
  | none => exact Option.isSome_iff_exists
  | some v => rw [← (exact_result h).1]; exact Option.isSome_iff_exists

theorem accepts_e (ok : accepts host child hs src = true) :
    ∃ out tree, src.lower host child hs = some out ∧
      E.check (Spawn.grants host child) (.part (.core out.piece.code.resources)) =
        some (tree,out.piece.plan) := by
  obtain ⟨out,pass⟩ := accepts_iff.mp ok
  obtain ⟨tree,check⟩ := Program.accepts_core pass
  exact ⟨out,tree,pass,check⟩

end SHITalgebra.L1.Metadata.Static
