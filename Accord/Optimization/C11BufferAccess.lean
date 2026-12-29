import Accord.IR.Plan

/-! 消去 get/set 前后成对的缓冲区头部暂存。只在当前块内查看相邻两条指令。 -/
namespace Accord.C11.BufferAccess

def fuse (x : Nat) (rest : List Op) : Option (ElementOp × CellLayout) :=
  match rest with
  | .elements (.get y item idx) l :: .drop :: _ =>
    if y = x then some (.get x item idx, l) else none
  | .elements (.set y idx item) l :: .mem (.write z 0) _ :: _ =>
    if y = x ∧ z = x then some (.set x idx item, l) else none
  | _ => none

variable {x : Nat} {rest : List Op} {k : ElementOp} {l : CellLayout}

theorem fuse_iff : fuse x rest = some (k, l) ↔
    (∃ item idx tail, k = .get x item idx ∧ rest = .elements k l :: .drop :: tail) ∨
    (∃ idx item label tail, k = .set x idx item ∧
      rest = .elements k l :: .mem (.write x 0) label :: tail) := by
  constructor
  · intro ok
    unfold fuse at ok
    split at ok
    · rename_i y item idx layout tail
      simp at ok
      obtain ⟨rfl, rfl, rfl⟩ := ok
      exact .inl ⟨item, idx, tail, rfl, rfl⟩
    · rename_i y idx item layout z label tail
      simp at ok
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := ok
      exact .inr ⟨idx, item, label, tail, rfl, rfl⟩
    · contradiction
  · rintro (⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩) <;> simp [fuse]

def writes (k : ElementOp) : Bool := k matches .set ..

theorem fuse_effects (ok : fuse x rest = some (k, l)) (label : String) :
    (Op.mem (.read x) label :: rest).flatMap Op.effects =
      [.read x] ++ (if writes k then [.write x 0] else []) ++
        (rest.drop 2).flatMap Op.effects := by
  rcases fuse_iff.mp ok with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ <;> rfl

-- 头部与元素数据分开。元素操作可以失败或更新其余状态，但不访问值栈。
structure Store (α β : Type) where
  headers : Nat → Option α
  data : β

variable {α β : Type} (element : ElementOp → CellLayout → Store α β → Check (Store α β))
  (isRc : α → Bool)

private def writable (s : Store α β) (x : Nat) : Bool :=
  (s.headers x).any fun h => !(isRc h)

-- 仅解释待替换的三个操作，失败保留首个错误。
def run : List Op → Store α β → List α → Check (Store α β × List α)
  | [], s, stack => .ok (s, stack)
  | .mem (.read y) _ :: ops, s, stack =>
    match s.headers y with
    | none => .error "RESOURCE"
    | some h => run ops s (h :: stack)
  | .elements op layout :: ops, s, stack =>
    (element op layout s).bind fun t => run ops t stack
  | .drop :: ops, s, _ :: stack => run ops s stack
  | .mem (.write y _) _ :: ops, s, h :: stack =>
    if writable isRc s y then
      run ops {s with headers := SHITalgebra.put s.headers y (some h)} stack
    else .error "RESOURCE"
  | _, _, _ => .error "PLAN"

def direct (x : Nat) (k : ElementOp) (l : CellLayout) (s : Store α β) (stack : List α) :
    Check (Store α β × List α) :=
  match s.headers x with
  | none => .error "RESOURCE"
  | some _ =>
    (element k l s).bind fun t =>
      if writes k && !writable isRc t x then .error "RESOURCE" else .ok (t, stack)

theorem fuse_eq (ok : fuse x rest = some (k, l)) (label : String) (s : Store α β)
    (stack : List α) (stable : ∀ t, element k l s = .ok t → t.headers x = s.headers x) :
    run element isRc (.mem (.read x) label :: rest.take 2) s stack =
      direct element isRc x k l s stack := by
  rcases fuse_iff.mp ok with ⟨item, idx, _, rfl, rfl⟩ | ⟨idx, item, _, _, rfl, rfl⟩
  · cases h : s.headers x <;> simp [run, direct, h, writes]
  · cases h : s.headers x with
    | none => simp [run, direct, h]
    | some v =>
      cases e : element (.set x idx item) l s with
      | error => simp [run, direct, h, e, Except.bind]
      | ok t =>
        have same : SHITalgebra.put t.headers x (some v) = t.headers := by
          funext y
          by_cases eq : y = x <;> simp [SHITalgebra.put, eq, stable t e, h]
        cases w : writable isRc t x <;>
          simp [run, direct, h, e, Except.bind, writes, w, same]

end Accord.C11.BufferAccess
