import SHITalgebra.Core.Storage.ReadJoin
import SHITalgebra.Core.Storage.Independent

/-! 分支退出后的所有者写入。沿用外层借用权限和各分支的实际存储出口。
本层只处理所有者直接写，不经借用名写入。 -/
namespace SHITalgebra.Storage.WriteJoin

open Protection (Code)
open Owner hiding check run

structure Context where
  loans : Borrow.Loans
  active : List Slot
  names : Owner.SharedScope.View

-- active 是仍在外层受保护的存储槽。所有者名和实际槽都须可写。
def writable (ctx : Context) (x : Owner.Name) (s : Slot) : Bool :=
  ctx.loans.available x && ctx.names.lookup x == some s && !ctx.active.contains s

def allow (st : State) (ctx : Context) (x : Owner.Name) (s i : Nat)
    (plans : List Code) : Bool :=
  writable ctx x s && Independent.separated st &&
    ReadJoin.allows (ReadJoin.limit st ctx.active ⟨.slot s,s⟩ plans) i

variable {st out : State} {ctx : Context} {x y : Owner.Name} {s i : Nat}
  {plans : List Code} {c : Code}

theorem allow_iff :
    allow st ctx x s i plans = true ↔
      ctx.loans.available x = true ∧ ctx.names.lookup x = some s ∧ s ∉ ctx.active ∧
      Independent.separated st = true ∧
      ReadJoin.allows (ReadJoin.limit st ctx.active ⟨.slot s,s⟩ plans) i = true := by
  simp [allow,writable,and_assoc]

-- 作用域内必须一直保护局部借用。通过后，后续写入只继承外层保护集合。
theorem scope_exit {r : Slot}
    (pass : Protection.check ctx.active st (.scope r c) = some out) :
    allow st ctx x s i (.scope r c :: plans) = allow st ctx x s i (c :: plans) := by
  have plain := (Protection.scope_iff.mp pass).1
  have same : ReadJoin.extent st ctx.active ⟨.slot s,s⟩ (.scope r c) =
      ReadJoin.extent st ctx.active ⟨.slot s,s⟩ c := by
    simp [ReadJoin.extent,pass,plain]
  cases plans <;> simp only [allow,ReadJoin.limit,same]

theorem outer_blocked (held : s ∈ ctx.active) : allow st ctx x s i plans = false := by
  simp [allow,writable,held]

-- 即使存储层无需额外 pin，共享借用也会单独冻结所有者。
theorem shared_blocked {l : Borrow.Loans} {env : Owner.Env}
    (entered : Borrow.enter l env .shared x y = some ctx.loans)
    (owner : l.root x = x) : allow st ctx x s i plans = false := by
  have closed := (Borrow.access_granted entered).2.2.1
  rw [owner] at closed
  simp [allow,writable,Borrow.Loans.available,closed]

private theorem owner_auth {l : Borrow.Loans} (openSlot : l.available x = true) (n : Nat) :
    l.root x = x ∧ Borrow.authorize l (.write x n) = some (.write x n) := by
  simp [Borrow.Loans.available] at openSlot
  obtain ⟨fresh,gate⟩ := openSlot
  cases g : l.gate x <;> simp [g,Borrow.Gate.openOwner] at gate
  simp [Borrow.authorize,Borrow.Loans.root,fresh,g,Borrow.Gate.allows]

-- 借用体可改变其他名字；后段在实际出口环境中验证。写入时不恢复旧环境。
theorem resume {env next : Owner.Env} {inner : Borrow.Loans} {body : Borrow.Code}
    {ops : List Owner.Instr} {h : Heap} (n : Nat)
    (wf : NoFuture h) (ok : OwnOK env (project h))
    (entered : Borrow.enter ctx.loans env .shared x y = some inner)
    (compiled : Borrow.compile inner env body = some (next,ops))
    (typed : (Owner.evalWith Table.step env (project h) ops).isSome)
    (bound : env x = some s) (pass : allow st ctx x s i plans = true) :
    next x = some s ∧ next y = none ∧ ctx.loans.alias y = none ∧
    Borrow.compile ctx.loans env
      (.seq (.borrow .shared x y body) (.atom (.write x n))) =
      some (next,ops ++ [.write x n]) := by
  obtain ⟨root,auth⟩ := owner_auth (allow_iff.mp pass).1 n
  obtain ⟨_,_,before,_,after,_,_,_,gone,fresh⟩ := Borrow.restored wf ok entered compiled typed
  rw [root,bound] at before
  rw [root,← Option.some.inj before] at after
  refine ⟨after,gone,fresh,?_⟩
  simp [Borrow.compile,entered,compiled,auth,Owner.resolve,after]


-- 实际出口的写入地址与所有其他活块分离，包括外层仍有借用的块。
theorem isolated (cover : Covers st) (valid : Valid st)
    (pass : allow st ctx x s i plans = true) (chosen : c ∈ plans) :
    ∃ u, run st (Protection.erase c) = some u ∧
      u.memory (ReadJoin.address u s i) = some (u.block s).backing ∧
      (∀ t, s ≠ t → u.table.live t = true → Disjoint (u.block s) (u.block t)) ∧
      ∀ t ∈ ctx.active, Disjoint (u.block s) (st.block t) := by
  obtain ⟨_,_,free,sep,bound⟩ := allow_iff.mp pass
  obtain ⟨u,ran,_,live,_,backing⟩ := ReadJoin.backed cover valid bound chosen
  obtain ⟨out,branch,_,_,_⟩ := ReadJoin.extent_iff.mp ((ReadJoin.limit_iff.mp bound).2 c chosen)
  obtain ⟨_,same,apart⟩ := Independent.separate_prefix cover valid
    ((Independent.separated_iff cover).mp sep) branch (List.prefix_refl _)
  obtain ⟨_,eq,_,held⟩ := Protection.all_prefix cover valid branch (List.prefix_refl _)
  rw [ran] at same eq
  cases same
  cases eq
  refine ⟨u,ran,backing,fun t ne ht => apart s t ne live ht,?_⟩
  intro t mem
  obtain ⟨on,unchanged,_⟩ := held t mem
  rw [← unchanged]
  exact apart s t (fun e => free (e ▸ mem)) live on

-- 用实际出口的名字和依赖记录解析写入，不能拿另一个候选的分配器替代。
theorem owner_write {logical : Owner.Creation.State} {pool : Owner.Provider.Pool} {p : Slot}
    (n : Nat) (cover : Covers st) (valid : Valid st)
    (pass : allow st ctx x s i plans = true) (chosen : c ∈ plans)
    (actual : run st (Protection.erase c) = some (pool p).store)
    (ok : Owner.Creation.OK logical) (view : Owner.SharedScope.Covers logical ctx.names)
    (agree : Owner.Provider.Matches logical pool) :
    Borrow.authorize ctx.loans (.write x n) = some (.write x n) ∧
    Owner.resolve logical.env (.write x n) = some (logical.env,[.use (.slot s) (.write n)]) ∧
    (s,p) ∈ logical.history.links ∧
    (∀ parent, Owner.Bundle.Needs logical.history.links s parent →
      logical.table.live parent = true) ∧
    i < ((pool p).store.block s).size ∧
    (pool p).store.memory (ReadJoin.address (pool p).store s i) =
      some ((pool p).store.block s).backing := by
  obtain ⟨avail,found,_,_,bound⟩ := allow_iff.mp pass
  have readable : ReadJoin.allows
      (ReadJoin.ownerLimit st ctx.active ctx.names x plans) i = true := by
    simp only [ReadJoin.ownerLimit,found]
    exact bound
  obtain ⟨_,same,_,edge,parents,inside,backing⟩ :=
    ReadJoin.owner_read cover valid readable chosen actual ok view agree
  rw [found] at same
  cases same
  have binding := (Owner.SharedScope.accessible ok view found).1
  exact ⟨(owner_auth avail n).2,by simp [Owner.resolve,binding],edge,parents,inside,backing⟩


-- 参考堆按整槽写回。与执行完选中分支的堆相比，只改目标载荷。
theorem write_sound {h : Heap} (n : Nat) (wf : NoFuture h) (proj : project h = st.table)
    (cover : Covers st) (valid : Valid st)
    (pass : allow st ctx x s i plans = true) (chosen : c ∈ plans) :
    ∃ u k final, run st (Protection.erase c) = some u ∧
      execute Heap.step h (erase (Protection.erase c)) = some k ∧
      execute Heap.step h (erase (Protection.erase c) ++ [.use (.slot s) (.write n)]) =
        some final ∧
      project final = u.table ∧ NoFuture final ∧ final.epoch = k.epoch ∧
      final.refs = k.refs ∧ final.data s = some n ∧
      ∀ t, t ≠ s → final.data t = k.data t := by
  obtain ⟨_,_,_,_,bound⟩ := allow_iff.mp pass
  obtain ⟨u,k,v,ran,exec,data,_,same,ok⟩ := ReadJoin.read_sound wf proj cover valid bound chosen
  refine ⟨u,k,k.applyAt s v (.write n),ran,exec,?_,?_,noFuture_apply k ok s v _,rfl,rfl,?_,?_⟩
  · rw [execute_append,exec]
    simp [execute,Heap.step,Heap.lookup,data]
  · rw [project_apply k ok s v _ data]
    exact same
  · simp [Heap.applyAt,put]
  · intro t ne
    simp [Heap.applyAt,put,ne]

end SHITalgebra.Storage.WriteJoin
