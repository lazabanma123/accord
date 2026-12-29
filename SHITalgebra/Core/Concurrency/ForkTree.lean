import SHITalgebra.Core.Concurrency.Reactive
import SHITalgebra.Core.Concurrency.SenderSpawn

/-! 结构化 fork 的权限分配。使用已经解析的资源键，同一张表内同一资源只有一个键。
一次分叉的两侧是父任务的后续与子任务。未列出的键只留在父侧。 -/
namespace SHITalgebra.ForkTree

open Storage.Reactive (Rights compatible)

structure Cut where
  moved : List Nat
  shared : List Nat

def Cut.ok (k : Cut) (p : Rights) : Bool :=
  k.moved.all (fun i => p i == some .excl && !k.shared.contains i) &&
  k.shared.all (fun i => (p i).isSome)

def Cut.parent (k : Cut) (p : Rights) : Rights := fun i =>
  if i ∈ k.moved then none else if i ∈ k.shared then some .shared else p i

def Cut.child (k : Cut) (p : Rights) : Rights := fun i =>
  if i ∈ k.moved then p i else if i ∈ k.shared then some .shared else none

-- 一份权限可保留、降为共享或不再可见。
def Below (a b : Rights) : Prop :=
  ∀ i, a i = none ∨ a i = b i ∨ (a i = some .shared ∧ b i = some .excl)

variable {k : Cut} {p a b l r : Rights}

theorem Below.trans (ha : Below a b) (hb : Below b p) : Below a p := by
  intro i
  specialize ha i
  specialize hb i
  grind

theorem narrow (sep : compatible l r) (ha : Below a l) (hb : Below b r) :
    compatible a b := by
  intro i
  specialize sep i
  specialize ha i
  specialize hb i
  grind

theorem split (pass : k.ok p = true) :
    Below (k.parent p) p ∧ Below (k.child p) p ∧ compatible (k.parent p) (k.child p) := by
  simp [Cut.ok,List.all_eq_true] at pass
  have both (i : Nat) (mem : i ∈ k.shared) : p i = some .excl ∨ p i = some .shared := by
    obtain ⟨_,present⟩ := pass
    specialize present i mem
    cases h : p i with
    | none => simp [h] at present
    | some m => cases m <;> simp
  unfold Below compatible
  refine ⟨?_,?_,?_⟩ <;> intro i <;>
    by_cases share : i ∈ k.shared <;> by_cases moved : i ∈ k.moved <;>
    simp [Cut.parent,Cut.child,share,moved] <;> grind

theorem grants (pass : k.ok p = true) :
    (∀ i ∈ k.moved, k.parent p i = none ∧ k.child p i = some .excl) ∧
    (∀ i ∈ k.shared, k.parent p i = some .shared ∧ k.child p i = some .shared) ∧
    (∀ i, i ∉ k.moved → i ∉ k.shared → k.parent p i = p i ∧ k.child p i = none) := by
  simp [Cut.ok,List.all_eq_true] at pass
  refine ⟨?_,?_,?_⟩
  · intro i h
    simp [Cut.parent,Cut.child,h,(pass.1 i h).1]
  · intro i h
    have ne : i ∉ k.moved := fun m => (pass.1 i m).2 h
    simp [Cut.parent,Cut.child,h,ne]
  · intro i m s
    simp [Cut.parent,Cut.child,m,s]

-- 子树已结束，恢复本层临时共享的权限，其余沿用父侧实际出口。
-- 仅恢复仍持有的共享绑定。假设键对应同一实例，未发生子任务向外转移。
def Cut.resume (k : Cut) (entry after : Rights) : Rights := fun i =>
  if i ∈ k.shared ∧ after i = some .shared then entry i else after i

theorem resume_bound {after : Rights} (pass : k.ok p = true)
    (localOnly : Below after (k.parent p)) :
    Below (k.resume p after) p ∧
    (∀ i ∈ k.moved, k.resume p after i = none) ∧
    (∀ i, i ∉ k.shared → k.resume p after i = after i) := by
  refine ⟨?_,?_,fun i h => by simp [Cut.resume,h]⟩
  · intro i
    unfold Cut.resume
    split
    · exact Or.inr (Or.inl rfl)
    · exact localOnly.trans (split pass).1 i
  · intro i moved
    have gone := (grants pass).1 i moved
    have absent : i ∉ k.shared := by
      intro h
      have both := (grants pass).2.1 i h
      grind
    specialize localOnly i
    simp [gone.1] at localOnly
    simp [Cut.resume,absent,localOnly]

-- 内层归还只能恢复到内层入口，不能提前解除祖先的共享限制。
theorem nested_shared {inner : Cut} {after : Rights} {i : Nat}
    (pass : k.ok p = true) (outerLoan : i ∈ k.shared) (innerLoan : i ∈ inner.shared)
    (held : after i = some .shared) :
    inner.resume (k.child p) after i = some .shared ∧
    inner.resume (k.parent p) after i = some .shared := by
  obtain ⟨left,right⟩ := (grants pass).2.1 i outerLoan
  simp [Cut.resume,innerLoan,held,right,left]

inductive Plan where
  | leaf
  | fork (cut : Cut) (parent child : Plan)

-- 按父侧在前的顺序列出并存的叶子。任何一层越权都拒绝整棵树。
def views (p : Rights) : Plan → Option (List Rights)
  | .leaf => some [p]
  | .fork k left right =>
    if k.ok p then do
      let ls ← views (k.parent p) left
      let rs ← views (k.child p) right
      return ls ++ rs
    else none

theorem leaves {plan : Plan} {out : List Rights} (ran : views p plan = some out) :
    (∀ t ∈ out, Below t p) ∧ out.Pairwise compatible := by
  induction plan generalizing p out with
  | leaf =>
    simp [views] at ran
    subst out
    simp [Below]
  | fork cut left right ihL ihR =>
    cases pass : cut.ok p <;> simp [views,pass,Option.bind_eq_some_iff] at ran
    obtain ⟨ls,hl,rs,hr,rfl⟩ := ran
    obtain ⟨leftBound,rightBound,sep⟩ := split pass
    obtain ⟨boundL,pairsL⟩ := ihL hl
    obtain ⟨boundR,pairsR⟩ := ihR hr
    refine ⟨?_,List.pairwise_append.mpr ⟨pairsL,pairsR,?_⟩⟩
    · intro t mem
      rcases List.mem_append.mp mem with h | h
      · exact (boundL t h).trans leftBound
      · exact (boundR t h).trans rightBound
    · exact fun t ht u hu => narrow sep (boundL t ht) (boundR u hu)

-- 当键是地址时，任意两棵子树各取一个叶子，可直接应用已有的双侧交错定理。
theorem across {left right : Plan} {ls rs : List Rights} (pass : k.ok p = true)
    (hl : views (k.parent p) left = some ls) (hr : views (k.child p) right = some rs)
    (ma : a ∈ ls) (mb : b ∈ rs) : compatible a b :=
  narrow (split pass).2.2 ((leaves hl).1 a ma) ((leaves hr).1 b mb)

-- 以下把键实例化为发送权限的所有者名。OwnOK 排除了同槽多个所有者名。
namespace Task

open Owner (Name)
open Owner.Senders (State)

variable {q i j : Nat} {s t : State q} {x y : Name} {plan : Plan}

def root (s : State q) : Rights := fun x => (s.grants.env x).map fun _ => .excl

-- 从同一张权限表分叉后，某个键至多属于一个独占叶子。
def exclusive (p : Rights) (plan : Plan) (i : Nat) (x : Name) : Bool :=
  (views p plan).any fun out => out[i]?.any fun v => v x == some .excl

theorem unique (one : exclusive p plan i x = true) (two : exclusive p plan j x = true) :
    i = j := by
  cases ran : views p plan with
  | none => simp [exclusive,ran] at one
  | some out =>
    cases a : out[i]? <;> simp [exclusive,ran,a] at one
    cases b : out[j]? <;> simp [exclusive,ran,b] at two
    obtain ⟨hi,rfl⟩ := List.getElem_of_getElem? a
    obtain ⟨hj,rfl⟩ := List.getElem_of_getElem? b
    have pairs := List.pairwise_iff_getElem.mp (leaves ran).2
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · have h := pairs i j hi hj lt x
      simp [one,two] at h
    · exact eq
    · have h := pairs j i hj hi gt x
      simp [one,two] at h

-- 在一次结构化分叉处汇合。子任务没有把权限移出，期间只发送消息，
-- 使用汇合时实际的状态 s 清理子任务持有的名字。共享的名字一直留在原表里。
theorem join (ok : s.Valid) (pass : k.ok (root s) = true) :
    ∃ t, Owner.Senders.leave s k.moved = some t ∧ t.Valid ∧
      root t = k.resume (root s) (k.parent (root s)) ∧
      (∀ x ∈ k.moved, root t x = none) ∧
      (∀ x ∈ k.shared, root t x = some .excl) ∧
      (∀ x, x ∉ k.moved → root t x = root s x) ∧
      t.box.env = s.box.env ∧ t.box.heap = s.box.heap ∧
      (t.box.sendClosed = true ↔ ∀ x r, s.grants.env x = some r → x ∈ k.moved) := by
  obtain ⟨t,ran,valid,exit,box,ends⟩ := Owner.Senders.scope ok k.moved
  have keep (x : Name) (hm : x ∉ k.moved) : root t x = root s x := by
    simp [root,exit.names,hm]
  refine ⟨t,ran,valid,?_,?_,?_,keep,?_,?_,ends⟩
  · funext i
    by_cases m : i ∈ k.moved
    · simp [root,exit.names,Cut.resume,Cut.parent,m]
    · rw [keep i m]
      by_cases h : i ∈ k.shared <;> simp [Cut.resume,Cut.parent,m,h]
  · intro x m
    simp [root,exit.names,m]
  · intro x share
    simp [Cut.ok,List.all_eq_true] at pass
    have ne : x ∉ k.moved := fun m => (pass.1 x m).2 share
    rw [keep x ne]
    have held := pass.2 x share
    cases h : s.grants.env x <;> simp [root,h] at held ⊢
  · rw [box]; split <;> rfl
  · rw [box]; split <;> rfl

end Task
end SHITalgebra.ForkTree
