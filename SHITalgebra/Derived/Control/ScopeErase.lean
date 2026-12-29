import SHITalgebra.Core.Control.ScopeStack
import SHITalgebra.Derived.Borrow.MixedBorrow

/-! 擦除 ScopeStack 已检查的整槽返回路径。保留共同前缀、分支方向和返回槽。
选择序列只用于对照执行路径，不在编译时枚举分支。 -/
namespace SHITalgebra.Owner.ScopeErase
open Structured (Code Observe)
open ScopeStack (Path)

inductive Tree where
  | leaf (ops : List Op)
  | branch (head : List Op) (yes no : Tree)
  deriving Repr

def Tree.prepend (xs : List Op) : Tree → Tree
  | .leaf ys => .leaf (xs ++ ys)
  | .branch ys a b => .branch (xs ++ ys) a b

-- 这里只接收 ScopeStack.compile 的输出形状。Move 在 lower 时更新环境。
def erase (e : Env) : Code → Option Tree
  | .block xs .caller => do
    let (_, ops) ← lower e xs
    return .leaf ops
  | .seq (.block xs .next) rest => do
    let (mid, ops) ← lower e xs
    let tail ← erase mid rest
    return Tree.prepend ops tail
  | .branch a b => do
    let yes ← erase e a
    let no ← erase e b
    return .branch [] yes no
  | _ => none

-- 公开入口先检查所有分支。出口只需向调用者标明一个结果槽。
def build (ret : Name) (path : Path) : Option (Slot × Tree) := do
  let (out, code) ← ScopeStack.compile ret Frame.start [] path
  let slot ← out.env ret
  let tree ← erase empty code
  return (slot, tree)

variable {f out : Frame []} {st : ScopeStack.Stack} {ret : Name} {path : Path}
  {c : Code} {e : Env} {t : Tree} {raw : List Op} {s : Slot}

-- 证明中暂时保留每个块和出口的对应关系。Tree 中没有名字或栈。
private inductive Match : Env → Code → Tree → Prop where
  | done {e mid xs ops} : lower e xs = some (mid, ops) →
      Match e (.block xs .caller) (.leaf ops)
  | step {e mid xs ops rest tail} : lower e xs = some (mid, ops) →
      Match mid rest tail → Match e (.seq (.block xs .next) rest) (tail.prepend ops)
  | branch {e a b u v} : Match e a u → Match e b v →
      Match e (.branch a b) (.branch [] u v)

private theorem Match.erases (h : Match e c t) : erase e c = some t := by
  induction h with
  | done lo => simp [erase, lo]
  | step lo _ ih => simp [erase, lo, ih]
  | branch _ _ left right => simp [erase, left, right]

private theorem compiled (pass : ScopeStack.compile ret f st path = some (out, c)) :
    ∃ tree, Match f.env c tree := by
  induction path generalizing f st out c with
  | enter body inner ih =>
    rw [ScopeStack.compile] at pass
    obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨mid, first, more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨_, _⟩, nested, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_, lo⟩ := Target.lower_of_advance first
    obtain ⟨_, tail⟩ := ih nested
    exact ⟨_, .step lo tail⟩
  | leave rest ih =>
    cases st with
    | nil => simp [ScopeStack.compile] at pass
    | cons ns outer =>
      rw [ScopeStack.compile] at pass
      obtain ⟨mid, first, more⟩ := Option.bind_eq_some_iff.mp pass
      obtain ⟨⟨_, _⟩, nested, eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨_, lo⟩ := Target.lower_of_advance first
      obtain ⟨_, tail⟩ := ih nested
      exact ⟨_, .step lo tail⟩
  | branch a b left right =>
    rw [ScopeStack.compile] at pass
    obtain ⟨⟨_, _⟩, yes, more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_, _⟩, no, more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_, u⟩ := left yes
    obtain ⟨_, v⟩ := right no
    exact ⟨_, .branch u v⟩
  | give src =>
    rw [ScopeStack.compile] at pass
    obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_, last, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_, lo⟩ := Target.lower_of_advance last
    exact ⟨_, .done lo⟩

theorem accepted (ret : Name) (path : Path) :
    (build ret path).isSome = (ScopeStack.compile ret Frame.start [] path).isSome := by
  cases pass : ScopeStack.compile ret Frame.start [] path with
  | none => simp [build, pass]
  | some p =>
    obtain ⟨last, code⟩ := p
    obtain ⟨_, h⟩ := compiled pass
    obtain ⟨s, bound⟩ := (ScopeStack.checked (by simp [ScopeStack.Covers, Frame.start, empty]) pass).1.1
    have he : erase empty code = _ := h.erases
    simp [build, pass, bound, he]

-- 每个分支独立消耗一个选择。多给或少给都无法得到完整轨迹。
def select : Code → List Bool → Option (List Instr)
  | .block xs .caller, [] => some xs
  | .seq (.block xs .next) rest, ds => (select rest ds).map (xs ++ ·)
  | .branch a b, d :: ds => if d then select a ds else select b ds
  | _, _ => none

def Tree.trace : Tree → List Bool → Option (List Op)
  | .leaf ops, [] => some ops
  | .branch head a b, d :: ds =>
    (if d then a.trace ds else b.trace ds).map (head ++ ·)
  | _, _ => none

private theorem trace_prepend (t : Tree) (ops : List Op) (ds : List Bool) :
    (t.prepend ops).trace ds = (t.trace ds).map (ops ++ ·) := by
  cases t <;> cases ds <;> simp [Tree.prepend, Tree.trace, Function.comp_def]

private theorem Match.paths (ok : Match e c t) (ds : List Bool) :
    t.trace ds = ((select c ds).bind (lower e)).map Prod.snd := by
  induction ok generalizing ds with
  | done lo => cases ds <;> simp [Tree.trace, select, lo]
  | @step e mid xs ops rest tail lo _ ih =>
    rw [trace_prepend, ih]
    cases sel : select rest ds with
    | none => simp [select, sel]
    | some ys => cases h : lower mid ys <;> simp [select, sel, lower_append, lo, h]
  | branch _ _ left right =>
    cases ds with
    | nil => rfl
    | cons d ds => cases d <;> simp [Tree.trace, select, left, right]

private theorem Match.complete (ok : Match e c t) (xs : List Instr) :
    Observe c xs (some .caller) ↔ ∃ ds, select c ds = some xs := by
  induction ok generalizing xs with
  | done lo =>
    constructor
    · intro obs; cases obs; exact ⟨[], rfl⟩
    · rintro ⟨ds, h⟩
      cases ds <;> simp [select] at h
      subst xs; exact .done
  | @step _ _ head _ rest _ lo _ ih =>
    constructor
    · intro obs
      cases obs with
      | leave first => cases first
      | pass first tail =>
        cases first
        obtain ⟨ds, h⟩ := (ih _).mp tail
        exact ⟨ds, by simp [select, h]⟩
    · rintro ⟨ds, h⟩
      obtain ⟨ys, sel, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .pass .done ((ih ys).mpr ⟨ds, sel⟩)
  | branch _ _ left right =>
    constructor
    · intro obs
      cases obs with
      | yes body =>
        obtain ⟨ds, h⟩ := (left _).mp body
        exact ⟨true :: ds, h⟩
      | no body =>
        obtain ⟨ds, h⟩ := (right _).mp body
        exact ⟨false :: ds, h⟩
    · rintro ⟨ds, sel⟩
      cases ds with
      | nil => contradiction
      | cons d ds =>
        cases d
        · exact .no ((right _).mpr ⟨ds, sel⟩)
        · exact .yes ((left _).mpr ⟨ds, sel⟩)

-- 每个已检查的返回观察都能选出。固定选择后，擦除前后产生同一条有序槽位轨迹。
theorem equivalent (pass : ScopeStack.compile ret Frame.start [] path = some (out, c))
    (built : build ret path = some (s, t)) :
    out.env ret = some s ∧
    (∀ ds, t.trace ds = ((select c ds).bind (lower empty)).map Prod.snd) ∧
    ∀ names, Observe c names (some .caller) ↔ ∃ ds, select c ds = some names := by
  obtain ⟨tree, h⟩ := compiled pass
  change Match empty c tree at h
  cases bound : out.env ret <;> simp [build, pass, bound, h.erases] at built
  obtain ⟨rfl, rfl⟩ := built
  exact ⟨rfl, h.paths, h.complete⟩

-- 从返回槽和擦除后的指令直接运行，不再查询名字表、作用域栈或清理列表。
theorem sound (built : build ret path = some (s, t)) {ds : List Bool}
    (picked : t.trace ds = some raw) :
    (∀ op ∈ raw, MixedBorrow.CRWF op) ∧
    ∃ h, SHITalgebra.run raw = some h ∧ NoFuture h ∧
      ∀ r, (h.data r).isSome = true ↔ r = s := by
  cases pass : ScopeStack.compile ret Frame.start [] path with
  | none => simp [build, pass] at built
  | some pair =>
    obtain ⟨last, code⟩ := pair
    obtain ⟨bound, eq, complete⟩ := equivalent pass built
    rw [eq] at picked
    obtain ⟨⟨env, ops⟩, selected, rfl⟩ := Option.map_eq_some_iff.mp picked
    obtain ⟨names, sel, lo⟩ := Option.bind_eq_some_iff.mp selected
    have obs := (complete names).mpr ⟨ds, sel⟩
    obtain ⟨final, h, ran, owns, wf, one⟩ := ScopeStack.sound pass obs
    obtain ⟨r, alive, only⟩ := one rfl
    have typed := (ScopeStack.checked (by simp [ScopeStack.Covers, Frame.start, empty]) pass).2
    have fin : Frame.start.advance names = some last := Structured.checked (typed Frame.start) obs
    obtain ⟨_, same⟩ := Target.lower_of_advance fin
    rw [show Frame.start.env = empty from rfl, lo] at same
    cases same
    obtain ⟨equality, run⟩ : last.env = final ∧ SHITalgebra.run ops = some h := by
      cases result : execute Heap.step {} ops <;>
        simp [Owner.run, evalWith, lo, SHITalgebra.run, result] at ran ⊢
      exact ran
    subst final
    have eqSlot : r = s := Option.some.inj (alive.symm.trans bound)
    exact ⟨MixedBorrow.lower_crwf lo, h, run, wf, eqSlot ▸ only⟩

-- 任意截断只保证可执行，不提前要求只剩结果槽。
theorem prefix_safe (built : build ret path = some (s, t)) {ds : List Bool}
    (picked : t.trace ds = some raw) {part : List Op} (cut : part <+: raw) :
    ∃ h, SHITalgebra.run part = some h := by
  obtain ⟨_, _, ran, _⟩ := sound built picked
  obtain ⟨tail, rfl⟩ := cut
  unfold SHITalgebra.run at ran
  rw [execute_append] at ran
  obtain ⟨h, before, _⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨h, before⟩

end SHITalgebra.Owner.ScopeErase
