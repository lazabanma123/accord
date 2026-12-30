import Accord.Optimization.C11BufferAccess
import Accord.Optimization.C11DenseLayout

/-! 从真实调用和过程体识别循环内不变的密集缓冲区头。只复用布局判定，
不缓存元素、下标或用户传入的逻辑长度。 -/
namespace Accord.C11.LoopView

structure Key where
  owner : Nat
  stride : Nat
  alignment : Nat
  deriving BEq, DecidableEq

private def values (fs : List (Nat × Ty)) := fs.all fun f => !f.2.resource

private def plain : Op → Bool
  | .push .. | .get .. | .set .. | .binary .. | .floating .. | .convert ..
  | .pack .. | .field .. | .drop | .port .. | .ret => true
  | .gather fs => values fs
  | _ => false

-- 只接受完整的融合块，避免前后夹带其他能更改头部或传播资源的操作。
private def access (mode : Passing) (xs : List Op) : Option CellLayout := do
  let [.mem (.read 1) _, op, tail] := xs | none
  let (k, l) ← BufferAccess.fuse 1 [op, tail]
  guard (!(l.elements matches .slots) && l.size != 0 && l.alignment != 0)
  guard (!BufferAccess.writes k || mode == .owned)
  return l

private def findLayout (mode : Passing) : Code → Option CellLayout
  | .block xs => access mode xs
  | .seq a b | .branch a b => findLayout mode a <|> findLayout mode b
  | _ => none

private def uniform (mode : Passing) (l : CellLayout) : Code → Bool
  | .block xs => xs.all plain || (access mode xs).any fun k =>
      k.size == l.size && k.alignment == l.alignment
  | .seq a b | .branch a b => uniform mode l a && uniform mode l b
  | .exit .returned => true
  | _ => false

-- 端口形状和操作都要匹配。名字只用于和 C 发射器相同的查找。
def call? (ps : Array Procedure) : Op → Option Key
  | .invoke t ((mode, owner) :: args) none outputs _ => do
    guard ((mode == .shared || mode == .owned) && outputs.all values)
    guard (args.all fun a => a.1 == .value || a.1 == .update)
    let p ← ps.find? (·.name == t.text)
    guard (p.output.isNone && p.modes == mode :: args.map Prod.fst && p.arity == args.length + 1)
    let l ← findLayout mode p.code
    guard (uniform mode l p.code)
    return ⟨owner, l.size, l.alignment⟩
  | _ => none

private def first? (ps : Array Procedure) : Code → Option Key
  | .block xs => xs.findSome? (call? ps)
  | .seq (.block xs) b =>
    if xs.all plain then first? ps b else xs.findSome? (call? ps)
  | _ => none

def allowed (ps : Array Procedure) (k : Key) (op : Op) :=
  plain op || call? ps op == some k

private def cleanup : Op → Bool
  | .mem (.free _) _ | .port .. => true
  | _ => false

-- 只有紧接函数返回的清理块才允许 free。循环条件在首轮前和循环尾各生成一次，遇 continue 回退。
def stable (ok : Op → Bool) : Code → Bool
  | .block xs => xs.all ok
  | .seq a b => (stable ok a && stable ok b) || match a, b with
    | .block xs, .exit .returned => xs.all cleanup
    | _, _ => false
  | .branch a b => stable ok a && stable ok b
  | .exit .stop | .exit .returned => true
  | .exit .again | .loop .. => false

def certify (ps : Array Procedure) (test : List Op) (body : Code) : Option Key := do
  guard (test.all plain)
  let k ← first? ps body
  guard (stable (allowed ps k) body)
  return k

-- 只收集正常落到循环尾的路径。提前返回后的清理不属于下一次迭代。
inductive ReturnsToLoop : Code → List Op → Prop where
  | block (xs) : ReturnsToLoop (.block xs) xs
  | seq : ReturnsToLoop a xs → ReturnsToLoop b ys → ReturnsToLoop (.seq a b) (xs ++ ys)
  | left : ReturnsToLoop a xs → ReturnsToLoop (.branch a b) xs
  | right : ReturnsToLoop b xs → ReturnsToLoop (.branch a b) xs

theorem stable_path (path : ReturnsToLoop c xs) (h : stable ok c = true) : xs.all ok = true := by
  induction path with
  | block => exact h
  | seq a b i j =>
    simp only [stable, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨ha, hb⟩ | h
    · simp [i ha, j hb]
    · split at h
      · cases b
      · contradiction
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp h).1
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp h).2

theorem certified_path (cert : certify ps test body = some k) (path : ReturnsToLoop body xs) :
    (test ++ xs).all (allowed ps k) = true := by
  simp only [certify, Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at cert
  split at cert <;> simp at cert
  rename_i ht
  rw [List.all_append, stable_path path cert.2, Bool.and_true]
  exact List.all_eq_true.mpr fun op h =>
    Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp ht op h))

-- 每个允许的操作满足局部保持条件时，正常回边上的任意动态下标都可复用入口判定。
-- step 也可改变载荷和下标。这里不假设整个循环的头部不变。
open DenseLayout in
theorem certified_lookup {α : Type} (cert : certify ps test body = some k)
    (header : α → Option Header) (step : α → Op → α)
    (localRule : ∀ s op, allowed ps k op = true → header (step s op) = header s)
    (path : ReturnsToLoop body xs) (s : α) (i : Index) :
    (prepare (header s) k.stride k.alignment).lookup i =
      original (header ((test ++ xs).foldl step s)) k.stride k.alignment i := by
  have keep : ∀ (ops : List Op) (a : α), ops.all (allowed ps k) = true →
      header (ops.foldl step a) = header a := by
    intro ops
    induction ops with
    | nil => intros; rfl
    | cons op ops ih =>
      intro a h
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact (ih (step a op) h.2).trans (localRule a op h.1)
  rw [keep _ _ (certified_path cert path), lookup_eq]

end Accord.C11.LoopView
