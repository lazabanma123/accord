import SHITalgebra.Core.Storage.SharedView

/-! 只研究已解析的、无副作用的字节视图表达式。由形参产生相对摘要，
   把调用者使用结果的代码放进已有词法借用块。 -/
namespace SHITalgebra.Owner.ReturnView
open SharedView

-- cut 是第几个标量形参，endPos 指当前来源的末端。
inductive Bound where
  | num (n : Nat) | cut (i : Nat) | endPos
  deriving DecidableEq, Repr

structure Span where
  src : Name
  lo : Bound
  hi : Bound

inductive Body where
  | aliasOf (dst src : Name) (rest : Body)
  | localBuffer (dst : Name) (rest : Body)
  | shared (s : Span)
  | exclusivePair (l r : Span)
  | branch (a b : Body)

inductive Summary where
  | read (arg : Nat) (lo hi : Bound)
  | partition (arg : Nat) (mid : Bound)
  deriving DecidableEq, Repr

def Summary.isRead : Summary → Bool
  | .read .. => true
  | .partition .. => false

-- 每个候选保留自己的形参和区间，不能把不同来源的上下界交叉组合。
def mergeViews (xs ys : List Summary) : Option (List Summary) :=
  if xs = ys ∨ (xs.all Summary.isRead ∧ ys.all Summary.isRead) then
    some (xs ++ ys).eraseDups
  else none

-- env 追踪局部名到切片形参编号的映射。局部存储没有可导出的来源。
def inferView (env : Name → Option Nat) : Body → Option (List Summary)
  | .aliasOf dst src rest => inferView (put env dst (env src)) rest
  | .localBuffer dst rest => inferView (put env dst none) rest
  | .shared s => do return [.read (← env s.src) s.lo s.hi]
  | .exclusivePair l r => do
    let i ← env l.src
    let j ← env r.src
    guard (i = j ∧ l.lo = .num 0 ∧ l.hi = r.lo ∧ r.hi = .endPos)
    return [.partition i l.hi]
  | .branch a b => do
    let x ← inferView env a
    let y ← inferView env b
    mergeViews x y

def Summary.origin : Summary → Nat
  | .read i _ _ | .partition i _ => i

-- 成功汇合时，候选恰为两臂的并集。
theorem branch_sources {env a b xs} (pass : inferView env (.branch a b) = some xs) :
    ∃ ls rs, inferView env a = some ls ∧ inferView env b = some rs ∧
      ∀ s, s ∈ xs ↔ s ∈ ls ∨ s ∈ rs := by
  obtain ⟨ls, hl, rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨rs, hr, merged⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨ls, rs, hl, hr, ?_⟩
  unfold mergeViews at merged
  split at merged
  · cases merged
    simp
  · contradiction

-- 任意层改名或局部遮蔽都不能凭空引入新的来源编号。
theorem origin_from_entry {env body xs s} (pass : inferView env body = some xs)
    (member : s ∈ xs) :
    ∃ x, env x = some s.origin := by
  induction body generalizing env xs with
  | aliasOf dst src rest ih =>
    obtain ⟨x, h⟩ := ih pass member
    by_cases eq : x = dst
    · exact ⟨src, by simpa [put, eq] using h⟩
    · exact ⟨x, by simpa [put, eq] using h⟩
  | localBuffer dst rest ih =>
    obtain ⟨x, h⟩ := ih pass member
    by_cases eq : x = dst
    · simp [put, eq] at h
    · exact ⟨x, by simpa [put, eq] using h⟩
  | shared r =>
    cases h : env r.src <;> simp [inferView, h] at pass
    subst xs
    obtain rfl := List.mem_singleton.mp member
    exact ⟨r.src, h⟩
  | exclusivePair l r =>
    obtain ⟨_, h, rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp checked
    cases eq
    obtain rfl := List.mem_singleton.mp member
    exact ⟨l.src, h⟩
  | branch a b ha hb =>
    obtain ⟨_, _, hl, hr, both⟩ := branch_sources pass
    exact ((both s).mp member).elim (ha hl) (hb hr)

def resolve (size : Nat) (args : List Nat) : Bound → Option Nat
  | .num n => some n
  | .cut i => args[i]?
  | .endPos => some size

-- 只需摘要、调用点实参和结果名。调用者在同一借用块内用完所有结果。
def instantiate (e : Context) (roots : List Name) (args : List Nat)
    (outputs : List Name) (body : Code) : Summary → Option Code
  | .read i lo hi => do
    let [out] := outputs | none
    let x ← roots[i]?
    let b ← source e x
    return .share x out (← resolve b.size args lo) (← resolve b.size args hi) body
  | .partition i mid => do
    let [l, r] := outputs | none
    let x ← roots[i]?
    let b ← source e x
    let k ← resolve b.size args mid
    guard (k ≤ b.size)
    return .split x [(some l, k), (some r, b.size - k)] body

def checkCall (e : Context) (roots : List Name) (args : List Nat)
    (outputs : List Name) (body after : Code) (s : Summary) := do
  let scope ← instantiate e roots args outputs body s
  compile e (.seq scope after)

theorem allowed_at_entry {e roots args outputs body after s events}
    (pass : checkCall e roots args outputs body after s = some events) :
    ∀ ev ∈ events, Allowed e ev := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp pass
  exact confined h

-- 静态检查每个候选，全部成功才接受。每条轨迹是一个可能的执行，不能拼接执行。
def checkViews (e : Context) (roots : List Name) (args : List Nat)
    (outputs : List Name) (body after : Code) (xs : List Summary) := do
  guard (!xs.isEmpty)
  xs.mapM (checkCall e roots args outputs body after)

theorem checked_views {e roots args outputs body after xs plans}
    (pass : checkViews e roots args outputs body after xs = some plans) :
    plans.map some = xs.map (checkCall e roots args outputs body after) := by
  obtain ⟨_, nonempty, checked⟩ := Option.bind_eq_some_iff.mp pass
  clear pass nonempty
  induction xs generalizing plans with
  | nil => simp at checked; simp [← checked]
  | cons hd tl ih =>
    rw [List.mapM_cons] at checked
    obtain ⟨events, head, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨tail, ok, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [List.map_cons, head, ih ok]

theorem every_plan_allowed {e roots args outputs body after xs plans}
    (pass : checkViews e roots args outputs body after xs = some plans)
    {events} (member : events ∈ plans) : ∀ ev ∈ events, Allowed e ev := by
  have h := List.mem_map_of_mem (f := some) member
  rw [checked_views pass] at h
  obtain ⟨_, _, checked⟩ := List.mem_map.mp h
  exact allowed_at_entry checked

-- 选择任一候选来源，其借用块都须能单独通过检查。
theorem every_candidate_checked {e roots args outputs body after xs plans}
    (pass : checkViews e roots args outputs body after xs = some plans)
    {s} (member : s ∈ xs) :
    ∃ events ∈ plans, checkCall e roots args outputs body after s = some events := by
  have h := List.mem_map_of_mem (f := checkCall e roots args outputs body after) member
  rw [← checked_views pass] at h
  obtain ⟨events, mem, eq⟩ := List.mem_map.mp h
  exact ⟨events, mem, eq.symm⟩

-- 每个只读候选对应的借用体都不能写入其来源的任何字节。
-- 后缀在原上下文中检查，不受本次借用限制。
theorem candidate_frozen {e roots args outputs body after xs plans x y lo hi}
    (ok : OK e) (pass : checkViews e roots args outputs body after xs = some plans)
    {s} (member : s ∈ xs)
    (inst : instantiate e roots args outputs body s = some (.share x y lo hi body)) :
    ∃ r during tail, source e x = some r ∧
      compile e (.share x y lo hi body) = some during ∧ compile e after = some tail ∧
      during ++ tail ∈ plans ∧
      ∀ addr v, Split.Contains r addr → (⟨addr, .write v⟩ : Split.Event) ∉ during := by
  obtain ⟨events, mem, checked⟩ := every_candidate_checked pass member
  simp only [checkCall, inst] at checked
  change compile e (.seq (.share x y lo hi body) after) = some events at checked
  obtain ⟨during, front, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨tail, back, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨inner, enter, ran⟩ := Option.bind_eq_some_iff.mp front
  have safe := share_ok ok enter
  obtain ⟨r, src, fresh, _, _, defn⟩ := share_iff.mp enter
  have ne : x ≠ y := by
    intro same
    subst y
    simp [source, fresh] at src
    have reserved := ok.reserved src
    rw [fresh] at reserved
    contradiction
  have frozen : inner.readers x = some r := by simp [defn, freeze, put, ne]
  refine ⟨r, during, tail, src, front, back, mem, ?_⟩
  intro addr v inside wrote
  exact safe.frozen frozen inside (confined ran _ wrote)

end SHITalgebra.Owner.ReturnView
