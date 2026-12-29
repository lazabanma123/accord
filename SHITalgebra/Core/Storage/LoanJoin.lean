import SHITalgebra.Core.Storage.WriteJoin

/-! 从所有者借出独占名，内层可临时转借。权限按词法嵌套恢复，
存储在整个独占期间持续受保护，后续指令使用实际出口环境。 -/
namespace SHITalgebra.Storage.LoanJoin

open Owner hiding check run
open Borrow (Loans Mode)

variable {l inner : Loans} {env next : Env} {r x y z : Name} {m : Mode}
  {body : Borrow.Code} {ops : List Instr}

-- 任意借用体（可含嵌套）结束后，下一条指令使用父层权限、子层出口绑定。
theorem continuation (entered : Borrow.enter l env m x y = some inner)
    (compiled : Borrow.compile inner env body = some (next,ops)) (tail : Borrow.Code) :
    Borrow.compile l env (.seq (.borrow m x y body) tail) =
      (Borrow.compile l next tail).map (fun p => (p.1,ops ++ p.2)) := by
  rw [Borrow.compile,Borrow.compile,entered]
  simp [compiled,Option.map_eq_bind,Function.comp_def]

-- 转借给共享读者后，任何深度的嵌套都不能发出对同一根的写入。
theorem frozen (entered : Borrow.enter l env .shared x y = some inner)
    (compiled : Borrow.compile inner env body = some (next,ops)) (n : Nat) :
    Instr.write (l.root x) n ∉ ops := by
  obtain ⟨_,_,held,freeze⟩ := Borrow.access_granted entered
  intro mem
  have safe := Borrow.protected_ops (r := l.root x) compiled
    (by simp [Loans.available,held]) _ mem
  simp [Borrow.Protect,freeze] at safe

-- 对曾有写权限的直接出借者，离开子块后可写。借用名 y 此时已经不能解析。
theorem resume {h : Heap} (n : Nat) (wf : NoFuture h) (ok : OwnOK env (project h))
    (writer : (l.gate (l.root x)).allows (l.root x) x .excl = true)
    (entered : Borrow.enter l env m x y = some inner)
    (compiled : Borrow.compile inner env body = some (next,ops))
    (typed : (evalWith Table.step env (project h) ops).isSome) :
    Borrow.compile l env (.seq (.borrow m x y body) (.atom (.write x n))) =
      some (next,ops ++ [.write (l.root x) n]) ∧
    Borrow.compile l env (.seq (.borrow m x y body) (.atom (.write y n))) = none := by
  obtain ⟨s,_,_,_,bound,_,_,_,gone,fresh⟩ := Borrow.restored wf ok entered compiled typed
  rw [continuation entered compiled,continuation entered compiled]
  constructor
  · simp [Borrow.compile,Borrow.authorize,writer,resolve,bound]
  · have root : l.root y = y := by simp [Loans.root,fresh]
    cases g : (l.gate y).allows y y .excl <;>
      simp [Borrow.compile,Borrow.authorize,root,g,resolve,gone]

-- 内层退出不会恢复未退出的外层。暂停的旧名字依然无法写入。
theorem still_blocked (entered : Borrow.enter l env m x y = some inner)
    (compiled : Borrow.compile inner env body = some (next,ops)) (n : Nat)
    (blocked : Borrow.authorize l (.write z n) = none) :
    Borrow.compile l env (.seq (.borrow m x y body) (.atom (.write z n))) = none := by
  rw [continuation entered compiled]
  simp [Borrow.compile,blocked]


-- 连续向下共享时，只要还有一层，原根就保持冻结。每一层都用实际的 enter。
def descend (l : Loans) (env : Env) (x : Name) : List Name → Option Loans
  | [] => some l
  | y :: ys => do
    let child ← Borrow.enter l env .shared x y
    descend child env y ys

def nest (x : Name) (body : Borrow.Code) : List Name → Borrow.Code
  | [] => body
  | y :: ys => .borrow .shared x y (nest y body ys)

theorem compile_nest (ys : List Name) :
    Borrow.compile l env (nest x body ys) =
      (descend l env x ys).bind fun child => Borrow.compile child env body := by
  induction ys generalizing x l with
  | nil => rfl
  | cons y ys ih =>
    rw [nest,Borrow.compile,descend]
    cases Borrow.enter l env .shared x y with
    | none => rfl
    | some child => exact ih

theorem nested_frozen {ys : List Name} (nonempty : ys ≠ [])
    (steps : descend l env x ys = some inner) :
    (inner.gate (l.root x)).frozen = true := by
  induction ys generalizing l x with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨child,entered,rest⟩ := Option.bind_eq_some_iff.mp steps
    obtain ⟨root,_,_,freeze⟩ := Borrow.access_granted entered
    cases ys with
    | nil => cases rest; exact freeze
    | cons z zs =>
      rw [← root]
      exact ih (by simp) rest

variable {st : State} {ctx : WriteJoin.Context} {s : Slot} {i : Nat}
  {plans : List Protection.Code} {c : Protection.Code}

-- 在外层检查独占借出的资格。每份计划都在 s 的保护范围内，禁止中途换块。
def prepare (st : State) (ctx : WriteJoin.Context) (env : Env) (r x : Name)
    (s : Slot) (i : Nat) (plans : List Protection.Code) : Option Loans :=
  if env r = some s ∧ WriteJoin.allow st ctx r s i (plans.map (.scope s)) = true then
    Borrow.enter ctx.loans env .excl r x
  else none

theorem prepare_iff :
    prepare st ctx env r x s i plans = some l ↔
      env r = some s ∧ WriteJoin.allow st ctx r s i (plans.map (.scope s)) = true ∧
      Borrow.enter ctx.loans env .excl r x = some l := by
  simp [prepare, and_assoc]

-- x 是唯一写者。所有者 r 在此期间也不能读。
theorem exclusive (pass : prepare st ctx env r x s i plans = some l) (n : Nat) :
    l.root x = r ∧ (l.gate (l.root x)).allows (l.root x) x .excl = true ∧
    Borrow.authorize l (.write x n) = some (.write r n) ∧
    Borrow.authorize l (.read r) = none ∧ Borrow.authorize l (.write r n) = none := by
  obtain ⟨bound,permitted,entered⟩ := prepare_iff.mp pass
  have available := (WriteJoin.allow_iff.mp permitted).1
  have fresh : ctx.loans.alias r = none := by
    simp [Loans.available] at available
    exact available.1
  have owner : ctx.loans.root r = r := by simp [Loans.root,fresh]
  obtain ⟨root,writer,_,_⟩ := Borrow.access_granted entered
  rw [owner] at root writer
  have ne : r ≠ x := by
    rintro rfl
    rw [(Borrow.enter_iff.mp entered).2.1] at bound
    contradiction
  have same : l.root r = ctx.loans.root r := by
    obtain ⟨_,_,_,_,rfl⟩ := Borrow.enter_iff.mp entered
    simp [Loans.root,Loans.extend,put,ne]
  exact ⟨root,by rwa [root],by simp [Borrow.authorize,root,writer],
    Borrow.exclusive_suspends entered ne same n⟩


-- 退出共享层后，x 可以写，y 已消失，r 仍在等待独占层退出。
theorem after_shared {h : Heap} (n : Nat) (wf : NoFuture h) (ok : OwnOK env (project h))
    (pass : prepare st ctx env r x s i plans = some l)
    (entered : Borrow.enter l env .shared x y = some inner)
    (compiled : Borrow.compile inner env body = some (next,ops))
    (typed : (evalWith Table.step env (project h) ops).isSome) :
    let part := Borrow.Code.borrow .shared x y body
    Borrow.compile l env (.seq part (.atom (.write x n))) =
      some (next,ops ++ [.write r n]) ∧
    Borrow.compile l env (.seq part (.atom (.write y n))) = none ∧
    Borrow.compile l env (.seq part (.atom (.write r n))) = none := by
  obtain ⟨root,writer,_,_,blocked⟩ := exclusive pass n
  obtain ⟨yes,no⟩ := resume n wf ok writer entered compiled typed
  rw [root] at yes
  exact ⟨yes,no,still_blocked entered compiled n blocked⟩

theorem after_exclusive {h : Heap} (n : Nat) (wf : NoFuture h) (ok : OwnOK env (project h))
    (pass : prepare st ctx env r x s i plans = some l)
    (compiled : Borrow.compile l env body = some (next,ops))
    (typed : (evalWith Table.step env (project h) ops).isSome) :
    let part := Borrow.Code.borrow .excl r x body
    Borrow.compile ctx.loans env (.seq part (.atom (.write r n))) =
      some (next,ops ++ [.write r n]) ∧
    Borrow.compile ctx.loans env (.seq part (.atom (.write x n))) = none := by
  obtain ⟨_,allowed,entered⟩ := prepare_iff.mp pass
  have available := (WriteJoin.allow_iff.mp allowed).1
  simp [Loans.available] at available
  have root : ctx.loans.root r = r := by simp [Loans.root,available.1]
  have writer := (Borrow.enter_iff.mp entered).2.2.2.1
  simpa only [root] using resume n wf ok writer entered compiled typed

-- 所有存储步骤（含只执行到一半的前缀）都必须保留独占借出的原块。
theorem pinned {part : List Proposal} (cover : Covers st) (valid : Valid st)
    (pass : prepare st ctx env r x s i plans = some l) (chosen : c ∈ plans)
    (pre : part <+: Protection.erase c) :
    ∃ u, run st part = some u ∧ Valid u ∧ Impact.Held (s :: ctx.active) st.block u := by
  have bound := (WriteJoin.allow_iff.mp (prepare_iff.mp pass).2.1).2.2.2.2
  obtain ⟨u,branch,_⟩ := ReadJoin.extent_iff.mp
    ((ReadJoin.limit_iff.mp bound).2 (.scope s c) (List.mem_map_of_mem chosen))
  rw [Protection.check] at branch
  exact Protection.all_prefix cover valid branch pre

-- 分配后仍要用真实出口的名字表和依赖记录解析 x 指向的所有者。
theorem resolve_write {logical : Owner.Creation.State} {pool : Owner.Provider.Pool} {p : Slot}
    (n : Nat) (cover : Covers st) (valid : Valid st)
    (pass : prepare st ctx env r x s i plans = some l) (chosen : c ∈ plans)
    (actual : run st (Protection.erase c) = some (pool p).store)
    (ok : Owner.Creation.OK logical) (view : Owner.SharedScope.Covers logical ctx.names)
    (agree : Owner.Provider.Matches logical pool) :
    Borrow.compile l logical.env (.atom (.write x n)) = some (logical.env,[.write r n]) ∧
    resolve logical.env (.write r n) = some (logical.env,[.use (.slot s) (.write n)]) ∧
    (s,p) ∈ logical.history.links ∧
    (∀ parent, Owner.Bundle.Needs logical.history.links s parent →
      logical.table.live parent = true) ∧
    i < ((pool p).store.block s).size ∧
    (pool p).store.memory (ReadJoin.address (pool p).store s i) =
      some ((pool p).store.block s).backing := by
  obtain ⟨_,resolved,rest⟩ := WriteJoin.owner_write n cover valid (prepare_iff.mp pass).2.1
    (c := .scope s c) (List.mem_map_of_mem chosen) actual ok view agree
  have auth := (exclusive pass n).2.2.1
  exact ⟨by simp [Borrow.compile,auth,resolved],resolved,rest⟩

-- 在分配器的真实出口上重放经 x 发出的写入。存储层只看见消解后的槽。
theorem write_sound {h : Heap} (n : Nat) (wf : NoFuture h) (proj : project h = st.table)
    (cover : Covers st) (valid : Valid st)
    (pass : prepare st ctx env r x s i plans = some l) (chosen : c ∈ plans) :
    Borrow.authorize l (.write x n) = some (.write r n) ∧
    ∃ u k final, run st (Protection.erase c) = some u ∧
      u.block s = st.block s ∧
      execute Heap.step h (erase (Protection.erase c)) = some k ∧
      execute Heap.step h (erase (Protection.erase c) ++ [.use (.slot s) (.write n)]) =
        some final ∧
      project final = u.table ∧ NoFuture final ∧ final.epoch = k.epoch ∧
      final.refs = k.refs ∧ final.data s = some n ∧
      ∀ t, t ≠ s → final.data t = k.data t := by
  have permitted := (prepare_iff.mp pass).2.1
  obtain ⟨u,k,final,ran,rest⟩ := WriteJoin.write_sound n wf proj cover valid permitted
    (c := .scope s c) (List.mem_map_of_mem chosen)
  obtain ⟨mid,eq,_,held⟩ := pinned cover valid pass chosen (List.prefix_refl _)
  rw [Protection.erase] at ran
  rw [ran] at eq
  cases eq
  exact ⟨(exclusive pass n).2.2.1,u,k,final,ran,(held s List.mem_cons_self).2.1,rest⟩

end SHITalgebra.Storage.LoanJoin
