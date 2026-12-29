import SHITalgebra.Core.Call.Rename
import SHITalgebra.Core.Borrow.NamedLoan

/-! 纯共享调用。形参是局部读者，多个读者可以指向同一槽。
入口借用表由调用者提供，退出时所有者和借用表都沿用原值。 -/
namespace SHITalgebra.Owner.SharedCall
open Borrow Nested

-- 仅限整槽读取和标量结果。表达式的操作数在绑定前是形参名。
structure Body where
  result : Scalar.Expr
  prelude : Plan := .leaf ⟨[],.stop⟩

def accepts (xs : List Name) : Instr → Bool
  | .read x => xs.contains x
  | _ => false

-- 禁止从控制流中交接所有者，标量结果统一在末尾计算。
def noHandoff : Plan → Bool
  | .leaf a => match a.dest with
    | .caller _ => false
    | _ => true
  | .leading _ rest => noHandoff rest
  | .loop _ arms rest => noHandoff (arms true) && noHandoff (arms false) && noHandoff rest

def valid (xs : List Name) (b : Body) : Bool :=
  decide xs.Nodup && noHandoff b.prelude && Call.inspect (accepts xs) b.prelude &&
    b.result.inputs.all xs.contains

structure Verified where
  params : List Name
  body : Body
  certified : valid params body = true

def verify (xs : List Name) (b : Body) : Option Verified :=
  if h : valid xs b then some ⟨xs,b,h⟩ else none

-- 每次调用只沿形参列表查权限。View 没有 move、free 或创建入口。
abbrev View := Name → Option Slot

variable {aliases : List Alias} {f : Frame aliases} {l : Loans} {v : Verified}
  {xs args : List Name} {view : View} {h : Heap}

def connect (l : Loans) (f : Frame aliases) : List Name → List Name → Option View
  | [], [] => some (fun _ => none)
  | x :: rest, a :: more => do
    let s ← NamedLoan.lookup l f.env f.table a
    let tail ← connect l f rest more
    return put tail x (some s)
  | _, _ => none

def link (v : Verified) (l : Loans) (f : Frame aliases) (args : List Name) :=
  connect l f v.params args

theorem arity (ok : connect l f xs args = some view) : xs.length = args.length := by
  induction xs generalizing args view with
  | nil => cases args <;> simp_all [connect]
  | cons x rest ih =>
    cases args with
    | nil => contradiction
    | cons a more =>
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,next,_⟩ := Option.bind_eq_some_iff.mp tail
      exact congrArg Nat.succ (ih next)

theorem authorized (ok : connect l f xs args = some view) :
    ∀ x ∈ xs, ∃ a ∈ args, ∃ s, view x = some s ∧
      (l.gate (l.root a)).allows (l.root a) a .shared = true ∧
      f.env (l.root a) = some s ∧ f.table.live s = true := by
  induction xs generalizing args view with
  | nil => simp
  | cons x rest ih =>
    cases args with
    | nil => contradiction
    | cons a more =>
      obtain ⟨s,access,tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨m,next,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      intro z hz
      by_cases same : z = x
      · exact ⟨a,by simp,s,by simp [put,same],NamedLoan.lookup_iff.mp access⟩
      obtain ⟨y,mem,t,bound,permit⟩ := ih next z ((List.mem_cons.mp hz).resolve_left same)
      exact ⟨y,List.mem_cons_of_mem _ mem,t,by simp [put,same,bound],permit⟩

theorem readable (ok : link v l f args = some view) (entry : project h = f.table)
    {x : Name} (mem : x ∈ v.params) :
    ∃ s n, view x = some s ∧ h.data s = some n := by
  obtain ⟨_,_,s,bound,_,_,live⟩ := authorized ok x mem
  rw [← entry] at live
  obtain ⟨n,val⟩ := Option.isSome_iff_exists.mp (show (h.data s).isSome = true from live)
  exact ⟨s,n,bound,val⟩

def trace (v : Verified) (ss : List Schedule) : List Instr :=
  (Nested.run v.body.prelude ss).code ++ v.body.result.inputs.map Instr.read

theorem reads_only (v : Verified) (ss : List Schedule) :
    ∀ i ∈ trace v ss, ∃ x ∈ v.params, i = .read x := by
  have good := v.certified
  simp only [valid,Bool.and_eq_true] at good
  intro i hi
  rcases List.mem_append.mp hi with pre | post
  · have yes := List.all_eq_true.mp (Call.inspect_sound good.1.2 ss) i pre
    cases i <;> simp_all [accepts]
  · obtain ⟨x,mem,rfl⟩ := List.mem_map.mp post
    exact ⟨x,List.contains_iff_mem.mp (List.all_eq_true.mp good.2 x mem),rfl⟩


-- 把每个读取发到对应的真实槽。没有把 View 当成所有权环境的步骤。
def lowerReads (view : View) : List Instr → Option (List Op)
  | [] => some []
  | .read x :: rest => do
    let s ← view x
    let tail ← lowerReads view rest
    return .use (.slot s) .read :: tail
  | _ => none

-- 参考堆中唯一可以改变的是读指令的结果寄存器。
theorem prefix_sound (ok : link v l f args = some view) (entry : project h = f.table)
    {part : List Instr} {ss : List Schedule} (pre : part <+: trace v ss) :
    ∃ ops n, lowerReads view part = some ops ∧
      execute Heap.step h ops = some {h with acc := n} ∧
      execute Table.step f.table ops = some f.table := by
  have allowed : ∀ i ∈ part, ∃ x ∈ v.params, i = .read x :=
    fun i hi => reads_only v ss i (pre.subset hi)
  clear pre
  induction part generalizing h with
  | nil => exact ⟨[],h.acc,rfl,rfl,rfl⟩
  | cons i rest ih =>
    obtain ⟨x,mem,rfl⟩ := allowed i (by simp)
    obtain ⟨s,n,bound,val⟩ := readable ok entry mem
    have live : f.table.live s = true := by rw [← entry]; simp [project,val]
    obtain ⟨ops,m,lowered,ran,checked⟩ := ih (h := {h with acc := n}) entry
      (fun j hj => allowed j (List.mem_cons_of_mem _ hj))
    refine ⟨.use (.slot s) .read :: ops,m,?_,?_,?_⟩
    · simp [lowerReads,bound,lowered]
    · simpa [execute,Heap.step,Heap.lookup,val,Heap.applyAt] using ran
    · simpa [execute,Table.step,Table.lookup,live,Table.applyAt] using checked

-- 与 Scalar 的 u32 加法共用溢出条件。无效读取与算术溢出分开报告。
def evaluate (view : View) (h : Heap) (expr : Scalar.Expr) : Except Scalar.Fault Nat :=
  let get := fun x => (view x).bind h.data
  if expr.inputs.all (fun x => (get x).isSome) then
    expr.eval fun x => (get x).getD 0
  else .error .invalid

theorem result_safe (ok : link v l f args = some view) (entry : project h = f.table) :
    evaluate view h v.body.result ≠ .error .invalid := by
  have inputs := (Bool.and_eq_true_iff.mp v.certified).2
  have allLive : v.body.result.inputs.all (fun x => ((view x).bind h.data).isSome) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨s,n,bound,val⟩ := readable ok entry
      (List.contains_iff_mem.mp (List.all_eq_true.mp inputs x hx))
    simp [bound,val]
  simp only [evaluate,allLive,ite_true]
  cases v.body.result <;> simp [Scalar.Expr.eval]
  split <;> simp

-- 即便两个实参位于同一槽，两个操作数也各自读取。两次读取都不消费它。
theorem repeated {x y a : Name} {s n : Nat} (ne : x ≠ y)
    (lookup : NamedLoan.lookup l f.env f.table a = some s)
    (data : h.data s = some n) :
    ∃ ρ, connect l f [x,y] [a,a] = some ρ ∧
      lowerReads ρ [.read x,.read y] = some [.use (.slot s) .read,.use (.slot s) .read] ∧
      evaluate ρ h (.add x y) =
        (if n + n < Scalar.limit then .ok (n+n) else .error .overflow) := by
  refine ⟨put (put (fun _ => none) y (some s)) x (some s),?_,?_,?_⟩
  · simp [connect,lookup]
  · simp [lowerReads,put,Ne.symm ne]
  · simp [evaluate,Scalar.Expr.inputs,Scalar.Expr.eval,put,Ne.symm ne,data]


def invoke (v : Verified) (view : View) (h : Heap) (ss : List Schedule) :
    Option (Heap × Except Scalar.Fault Nat) := do
  let ops ← lowerReads view (trace v ss)
  let last ← execute Heap.step h ops
  return (last,evaluate view last v.body.result)

-- 运算溢出也保持原来的资源表，调用者可以据此处理失败。
theorem returned (ok : link v l f args = some view) (entry : project h = f.table)
    (ss : List Schedule) :
    ∃ n, invoke v view h ss =
      some ({h with acc := n},evaluate view h v.body.result) ∧
      evaluate view h v.body.result ≠ .error .invalid := by
  obtain ⟨ops,n,lowered,ran,_⟩ := prefix_sound ok entry (List.prefix_refl (trace v ss))
  refine ⟨n,?_,result_safe ok entry⟩
  unfold invoke
  rw [lowered]
  change (execute Heap.step h ops).bind _ = _
  rw [ran]
  rfl

-- 将同槽加法连到实际调用。结果只可能是两倍或溢出。
theorem sum_same {x y a : Name} {s n : Nat}
    (params : v.params = [x,y]) (sum : v.body.result = .add x y)
    (entry : project h = f.table)
    (lookup : NamedLoan.lookup l f.env f.table a = some s) (data : h.data s = some n)
    (ss : List Schedule) :
    ∃ ρ acc, link v l f [a,a] = some ρ ∧
      invoke v ρ h ss = some ({h with acc := acc},
        if n + n < Scalar.limit then .ok (n+n) else .error .overflow) := by
  have good := v.certified
  simp only [valid,Bool.and_eq_true] at good
  have ne : x ≠ y := by simpa [params] using of_decide_eq_true good.1.1.1
  obtain ⟨ρ,bound,_,eval⟩ := repeated ne lookup data
  have linked : link v l f [a,a] = some ρ := by simpa [link,params] using bound
  obtain ⟨acc,ran,_⟩ := returned linked entry ss
  exact ⟨ρ,acc,linked,by rwa [sum,eval] at ran⟩

-- 后续代码仍须通过调用前的借用门与整槽检查，不能绕过已有的权限限制。
theorem caller_sound {body : Borrow.Code} {tail : List Instr} {e : Env} {out : Frame aliases}
    (wf : NoFuture h) (entry : project h = f.table)
    (ok : link v l f args = some view) (ss : List Schedule)
    (auth : Borrow.compile l f.env body = some (e,tail))
    (checked : f.advance tail = some out) :
    ∃ mid result last, invoke v view h ss = some (mid,result) ∧
      result ≠ .error .invalid ∧ evalWith Heap.step f.env mid tail = some (e,last) ∧
      e = out.env ∧ project last = out.table ∧ OwnOK e (project last) ∧ NoFuture last := by
  obtain ⟨n,ran,safe⟩ := returned ok entry ss
  let mid := {h with acc := n}
  have proj : project mid = f.table := entry
  have typed := Frame.advance_iff.mp checked
  have eq : e = out.env := by
    obtain ⟨ops,lo⟩ := Borrow.replay auth
    unfold evalWith at typed
    rw [lo] at typed
    cases step : execute Table.step f.table ops <;> simp [step] at typed
    exact typed.1
  rw [← proj] at typed
  have validMid : NoFuture mid := wf
  obtain ⟨owns,last,done,final,future⟩ := Owner.sound validMid (proj.symm ▸ f.owns) typed
  subst e
  exact ⟨mid,_,last,ran,safe,done,rfl,final,final.symm ▸ owns,future⟩


-- 读者名只在 View 中。每个读到的槽都有唯一的原所有者。
theorem one_owner (ok : link v l f args = some view) {x : Name} {s : Slot}
    (mem : x ∈ v.params) (bound : view x = some s) :
    ∃ owner, f.env owner = some s ∧ ∀ z, f.env z = some s → z = owner := by
  obtain ⟨a,_,t,atX,_,atRoot,_⟩ := authorized ok x mem
  rw [bound] at atX
  cases atX
  exact ⟨l.root a,atRoot,fun _ hz => f.owns.unique hz atRoot⟩

-- 调用前没有外层借用时，可经原名释放一次。这里检查单个整槽，
-- 聚合清理仍须遵守调用者的分配器依赖顺序。
theorem release_once (ok : link v {} f args = some view) (entry : project h = f.table)
    (ss : List Schedule) {a : Name} {s : Slot} (bound : f.env a = some s) :
    ∃ mid result last, invoke v view h ss = some (mid,result) ∧
      evalWith Heap.step f.env mid [.free a] = some (put f.env a none,last) ∧
      last.data s = none ∧ last.epoch s = h.epoch s + 1 ∧
      evalWith Heap.step (put f.env a none) last [.free a] = none := by
  obtain ⟨acc,ran,_⟩ := returned ok entry ss
  have live := (f.owns.cover s).mpr ⟨a,bound⟩
  rw [← entry] at live
  obtain ⟨n,val⟩ := Option.isSome_iff_exists.mp (show (h.data s).isSome = true from live)
  let mid := {h with acc := acc}
  refine ⟨mid,_,mid.applyAt s n .free,ran,?_,?_,?_,?_⟩
  · simp [evalWith,lower,resolve,bound,execute,Heap.step,Heap.lookup,mid,val]
  · simp [Heap.applyAt,put]
  · simp [Heap.applyAt,put,mid]
  · simp [evalWith,lower,resolve,put]

end SHITalgebra.Owner.SharedCall
