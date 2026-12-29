import SHITalgebra.Core.Storage.Alternatives
import SHITalgebra.Core.Borrow.SharedScope

/-! 分配计划选择后的公共读取。只汇合访问所需的槽与长度，
运行时沿选中的出口查基址和存储世代。 -/
namespace SHITalgebra.Storage.ReadJoin

open Protection (Code)

-- .slot 表示已由上层解析的当前所有者槽，.ref 保留绑定时的实例要求。
structure Source where
  place : Place
  slot : Slot

def extent (st : State) (active : List Slot) (src : Source) (c : Code) : Option Nat := do
  let out ← Protection.check active st c
  if out.table.lookup src.place = some src.slot ∧ out.table.live src.slot = true then
    some (out.block src.slot).size
  else none

-- 拒绝空候选与任一不可用的出口。零长度仍允许汇合，但没有合法的读取偏移。
def limit (st : State) (active : List Slot) (src : Source) : List Code → Option Nat
  | [] => none
  | [c] => extent st active src c
  | c :: d :: rest => do
    let n ← extent st active src c
    let m ← limit st active src (d :: rest)
    return min n m

def allows (bound : Option Nat) (i : Nat) := bound.any (fun n => decide (i < n))

variable {st out : State} {active : List Slot} {src : Source} {i : Nat}
  {plans : List Code} {c : Code}

theorem extent_iff :
    allows (extent st active src c) i = true ↔
      ∃ u, Protection.check active st c = some u ∧ u.table.lookup src.place = some src.slot ∧
        u.table.live src.slot = true ∧ i < (u.block src.slot).size := by
  cases h : Protection.check active st c with
  | none => simp [allows,extent,h]
  | some u =>
    by_cases ok : u.table.lookup src.place = some src.slot ∧ u.table.live src.slot = true
    · simp [allows,extent,h,ok]
    · simp [allows,extent,h,ok]
      exact fun found live => False.elim (ok ⟨found,live⟩)

-- 只需检查一次公共上界。两臂不必有相同基址、存储世代或完整块长。
theorem limit_iff :
    allows (limit st active src plans) i = true ↔
      plans ≠ [] ∧ ∀ p ∈ plans, allows (extent st active src p) i = true := by
  induction plans with
  | nil => simp [limit,allows]
  | cons p ps ih =>
    cases ps with
    | nil => simp [limit]
    | cons q rest =>
      have both : allows (limit st active src (p :: q :: rest)) i = true ↔
          allows (extent st active src p) i = true ∧
          allows (limit st active src (q :: rest)) i = true := by
        rw [limit]
        cases extent st active src p <;> cases limit st active src (q :: rest) <;>
          simp [allows]
        omega
      rw [both,ih]
      simp

theorem accepted (cover : Covers st) (valid : Valid st)
    (pass : allows (limit st active src plans) i = true) :
    Alternatives.accept st plans active = true := by
  obtain ⟨ne,all⟩ := limit_iff.mp pass
  apply (Alternatives.accept_iff cover valid).mpr
  refine ⟨ne,?_⟩
  intro p mem
  obtain ⟨u,ok,_⟩ := extent_iff.mp (all p mem)
  exact ⟨u,ok⟩


-- 汇合后禁止使用只在部分路径有效的旧别名，哪怕所有路径都复用了同一槽号。
theorem missing_ref {a : Alias} {s : Slot} (chosen : c ∈ plans)
    (branch : Protection.check active st c = some out) (gone : out.table.refs a = none) :
    limit st active ⟨.ref a,s⟩ plans = none := by
  induction plans with
  | nil => rfl
  | cons p rest ih =>
    have dead : extent st active ⟨.ref a,s⟩ c = none := by
      simp [extent,branch,Table.lookup,gone]
    rcases List.mem_cons.mp chosen with rfl | later
    · cases rest <;> simp [limit,dead]
    · cases rest with
      | nil => contradiction
      | cons q rest =>
        rw [limit,ih later]
        cases extent st active ⟨.ref a,s⟩ p <;> rfl

def address (u : State) (s : Slot) (offset : Nat) := (u.block s).base + offset

theorem backed (cover : Covers st) (valid : Valid st)
    (pass : allows (limit st active src plans) i = true) (chosen : c ∈ plans) :
    ∃ u, run st (Protection.erase c) = some u ∧
      u.table.lookup src.place = some src.slot ∧ u.table.live src.slot = true ∧
      i < (u.block src.slot).size ∧
      u.memory (address u src.slot i) = some (u.block src.slot).backing := by
  obtain ⟨u,ok,found,live,inside⟩ := extent_iff.mp ((limit_iff.mp pass).2 c chosen)
  have ran := Protection.replay ok
  exact ⟨u,ran,found,live,inside,(run_sound cover valid ran).2.1 _ live i inside⟩

-- 同一条读指令在实际分支之后执行。参考堆以整槽为单位，地址结论单独由 backed 给出。
theorem read_sound {h : Heap} (wf : NoFuture h) (proj : project h = st.table)
    (cover : Covers st) (valid : Valid st)
    (pass : allows (limit st active src plans) i = true) (chosen : c ∈ plans) :
    ∃ u k value, run st (Protection.erase c) = some u ∧
      execute Heap.step h (erase (Protection.erase c)) = some k ∧
      k.data src.slot = some value ∧
      execute Heap.step h (erase (Protection.erase c) ++ [.use src.place .read]) =
        some {k with acc := value} ∧ project k = u.table ∧ NoFuture k := by
  obtain ⟨u,ran,found,live,_⟩ := backed cover valid pass chosen
  obtain ⟨k,exec,same,ok⟩ := erase_sound wf proj cover valid ran
  rw [← same] at found live
  have lookup : k.lookup src.place = some src.slot := by
    have eq : (project k).lookup src.place = k.lookup src.place := by cases src.place <;> rfl
    exact eq.symm.trans found
  obtain ⟨v,data⟩ := Option.isSome_iff_exists.mp live
  refine ⟨u,k,v,ran,exec,data,?_,same,ok⟩
  rw [execute_append,exec]
  simp [execute,Heap.step,lookup,data,Heap.applyAt]


-- 上层提供公共名字表。调用方不能仅凭已知槽号获得所有者权限。
def ownerLimit (st : State) (active : List Slot) (names : Owner.SharedScope.View)
    (x : Owner.Name) (plans : List Code) : Option Nat := do
  let s ← names.lookup x
  limit st active ⟨.slot s,s⟩ plans

-- 每个选中出口仍须与自己的所有者表、分配器池和依赖记录相符。
theorem owner_read {logical : Owner.Creation.State} {names : Owner.SharedScope.View}
    {x : Owner.Name} {pool : Owner.Provider.Pool} {p : Slot}
    (cover : Covers st) (valid : Valid st)
    (pass : allows (ownerLimit st active names x plans) i = true) (chosen : c ∈ plans)
    (actual : run st (Protection.erase c) = some (pool p).store)
    (ok : Owner.Creation.OK logical) (view : Owner.SharedScope.Covers logical names)
    (agree : Owner.Provider.Matches logical pool) :
    ∃ s, names.lookup x = some s ∧
      Owner.resolve logical.env (.read x) = some (logical.env,[.use (.slot s) .read]) ∧
      (s,p) ∈ logical.history.links ∧
      (∀ parent, Owner.Bundle.Needs logical.history.links s parent →
        logical.table.live parent = true) ∧
      i < ((pool p).store.block s).size ∧
      (pool p).store.memory (address (pool p).store s i) =
        some ((pool p).store.block s).backing := by
  cases found : names.lookup x with
  | none => simp [ownerLimit,found,allows] at pass
  | some s =>
    simp only [ownerLimit,found] at pass
    obtain ⟨binding,_,parents⟩ := Owner.SharedScope.accessible ok view found
    obtain ⟨u,ran,_,live,inside,backing⟩ := backed (src := ⟨.slot s,s⟩) cover valid pass chosen
    rw [actual] at ran
    cases ran
    exact ⟨s,rfl,by simp [Owner.resolve,binding],(agree s p).mp live,parents,inside,backing⟩

end SHITalgebra.Storage.ReadJoin
