import SHITalgebra.Core.Borrow.Borrow

/-! 普通 u32 局部值。输入是带计算表达式的资源指令，输出直接解释为赋值和
读取的组合。没有独立的值指令集。只考虑名字与槽一一对应的私有标量块。 -/
namespace SHITalgebra.Scalar
open Owner.Borrow

abbrev limit : Nat := 4294967296

inductive Expr where
  | lit (n : Fin limit)
  | copy (x : Slot)
  | add (x y : Slot)

inductive Cmd where
  | create (dst : Slot) (e : Expr)
  | write (dst : Slot) (e : Expr)
  | read (x : Slot)
  | free (x : Slot)

inductive Fault where
  | invalid
  | overflow
  deriving Repr, DecidableEq

def Expr.inputs : Expr → List Slot
  | .lit _ => []
  | .copy x => [x]
  | .add x y => [x,y]

def Expr.eval (get : Slot → Nat) : Expr → Except Fault Nat
  | .lit n => .ok n.val
  | .copy x => .ok (get x)
  | .add x y =>
    let sum := get x + get y
    if sum < limit then .ok sum else .error .overflow

def Cmd.dst : Cmd → Slot
  | .create x _ | .write x _ | .read x | .free x => x

def Cmd.rhs : Cmd → Expr
  | .create _ e | .write _ e => e
  | .read _ | .free _ => .lit 0

def Cmd.op (i : Cmd) (n : Nat) : Op :=
  match i with
  | .create x _ => .create x n
  | .write x _ => .use (.slot x) (.write n)
  | .read x => .use (.slot x) .read
  | .free x => .use (.slot x) .free

-- 固定借用环境。未知来源、可观察析构、产生新借用等不在本片段的语法中。
def eligible (l : Loans) (i : Cmd) : Bool :=
  l.available i.dst && i.rhs.inputs.all l.available

def checkStep (l : Loans) (t : Table) (i : Cmd) : Option Table :=
  if eligible l i && i.rhs.inputs.all t.live then t.step (i.op 0) else none

def check (l : Loans) : Table → List Cmd → Option Table
  | t, [] => some t
  | t, i :: rest => (checkStep l t i).bind fun u => check l u rest

-- 参考执行时单独检查读取和资源操作，区分非法访问与算术溢出。
def sourceStep (h : Heap) (i : Cmd) : Except Fault Heap := do
  if !(i.rhs.inputs.all fun s => (h.data s).isSome) then throw .invalid
  let n ← i.rhs.eval fun s => (h.data s).getD 0
  match h.step (i.op n) with
  | some k => return k
  | none => throw .invalid

def source : List Cmd → Heap → Except Fault Heap
  | [], h => .ok h
  | i :: rest, h => (sourceStep h i).bind (source rest)

structure Values where
  data : Slot → Nat := fun _ => 0
  acc : Nat := 0

-- 目标没有 live、refs 或 epoch。释放连清零也不做。
def assign (x : Slot) (e : Expr) (v : Values) : Except Fault Values := do
  let n ← e.eval v.data
  return {v with data := put v.data x n}

def erase : List Cmd → Values → Except Fault Values
  | [], v => .ok v
  | .free _ :: rest, v => erase rest v
  | .read x :: rest, v => erase rest {v with acc := v.data x}
  | .create x e :: rest, v | .write x e :: rest, v =>
    (assign x e v).bind (erase rest)

-- 只比较仍存活的值。死槽可以保留任意内容。
structure Agree (t : Table) (h : Heap) (v : Values) : Prop where
  table : project h = t
  acc : v.acc = h.acc
  data : ∀ x, t.live x = true → h.data x = some (v.data x)

variable {h : Heap} {v : Values} {t u : Table} {l : Loans} {i : Cmd} {xs : List Cmd}

theorem loan_blocks {env : Owner.Env} {m : Mode} {x y : Owner.Name} {inner : Loans}
    (loan : enter l env m x y = some inner)
    (hit : i.dst = l.root x ∨ l.root x ∈ i.rhs.inputs) : checkStep inner t i = none := by
  have gate := (access_granted loan).2.2.1
  have held : inner.available (l.root x) = false := by simp [Loans.available,gate]
  have blocked : eligible inner i = false := by
    rcases hit with eq | mem
    · simp [eligible,eq,held]
    · have no : i.rhs.inputs.all inner.available ≠ true := by
        intro all
        exact Bool.false_ne_true (held.symm.trans (List.all_eq_true.mp all _ mem))
      simp [eligible, Bool.eq_false_iff.mpr no]
  simp [checkStep,blocked]

private theorem inputs (a : Agree t h v) (pass : checkStep l t i = some u) :
    (i.rhs.inputs.all fun s => (h.data s).isSome) = true ∧
    i.rhs.eval (fun s => (h.data s).getD 0) = i.rhs.eval v.data ∧
    ∀ n, t.step (i.op n) = some u := by
  unfold checkStep at pass
  split at pass
  case isFalse => contradiction
  rename_i gate
  have alive := (Bool.and_eq_true_iff.mp gate).2
  have same (s) (mem : s ∈ i.rhs.inputs) := a.data s (List.all_eq_true.mp alive _ mem)
  refine ⟨List.all_eq_true.mpr (fun s mem => by simp [same s mem]), ?_, ?_⟩
  · generalize i.rhs = e at same ⊢
    cases e with
    | lit => rfl
    | copy x => simp [Expr.eval,same x (by simp [Expr.inputs])]
    | add x y => simp [Expr.eval,same x (by simp [Expr.inputs]),same y (by simp [Expr.inputs])]
  · intro n
    cases i <;> exact pass

private def effect (v : Values) (n : Nat) : Cmd → Values
  | .create x _ | .write x _ => {v with data := put v.data x n}
  | .read x => {v with acc := v.data x}
  | .free _ => v

private theorem store_agrees {x n : Nat} {k : Heap} (a : Agree t h v)
    (table : project k = u) (data : k.data = put h.data x (some n)) (acc : k.acc = h.acc) :
    Agree u k {v with data := put v.data x n} := by
  refine ⟨table,a.acc.trans acc.symm,?_⟩
  intro z live
  by_cases e : z = x
  · simp [data,put,e]
  · rw [← table] at live
    have old : t.live z = true := by
      rw [← a.table]
      simpa [project,data,put,e] using live
    simp [data,put,e,a.data z old]

private theorem commit (wf : NoFuture h) (a : Agree t h v) {n : Nat}
    (typed : t.step (i.op n) = some u) :
    ∃ k, h.step (i.op n) = some k ∧ NoFuture k ∧ Agree u k (effect v n i) := by
  obtain ⟨sim,preserve⟩ := step_correct h wf (i.op n)
  rw [a.table, typed] at sim
  obtain ⟨k,ran,table⟩ := Option.map_eq_some_iff.mp sim.symm
  refine ⟨k,ran,preserve k ran,?_⟩
  cases i with
  | create x e =>
    simp only [Cmd.op,Heap.step] at ran
    split at ran
    · contradiction
    · cases ran
      exact store_agrees a table rfl rfl
  | write x e =>
    cases atX : h.data x <;> simp [Cmd.op,Heap.step,Heap.lookup,atX] at ran
    subst k
    exact store_agrees a table rfl rfl
  | read x =>
    have live : t.live x = true := by
      cases lx : t.live x with
      | true => rfl
      | false => simp [Cmd.op,Table.step,Table.lookup,lx] at typed
    simp [Cmd.op,Heap.step,Heap.lookup,a.data x live] at ran
    subst k
    refine ⟨table,rfl,?_⟩
    intro z hz
    rw [← table] at hz
    apply a.data z
    rw [← a.table]
    exact hz
  | free x =>
    cases atX : h.data x <;> simp [Cmd.op,Heap.step,Heap.lookup,atX] at ran
    subst k
    refine ⟨table,a.acc,?_⟩
    intro z hz
    rw [← table] at hz
    by_cases eq : z = x
    · simp [project,Heap.applyAt,put,eq] at hz
    · have old : t.live z = true := by
        rw [← a.table]
        simpa [project,Heap.applyAt,put,eq] using hz
      simp [effect,Heap.applyAt,put,eq,a.data z old]

private theorem erase_cons :
    erase (i :: xs) v = (i.rhs.eval v.data).bind (fun n => erase xs (effect v n i)) := by
  cases i with
  | free | read => rfl
  | create x e | write x e =>
    cases he : e.eval v.data <;> simp [erase,Cmd.rhs,assign,he,Pure.pure,Except.pure,Bind.bind,Except.bind,effect]

-- 成功时保持投影。已检查程序唯一允许的运行错误是加法溢出。
inductive Same (out : Table) : Except Fault Heap → Except Fault Values → Prop where
  | done {k w} : NoFuture k → Agree out k w → Same out (.ok k) (.ok w)
  | overflow : Same out (.error .overflow) (.error .overflow)

theorem simulation (wf : NoFuture h) (a : Agree t h v) (pass : check l t xs = some u) :
    Same u (source xs h) (erase xs v) := by
  induction xs generalizing t h v with
  | nil => cases pass; exact .done wf a
  | cons i rest ih =>
    obtain ⟨mid,step,tail⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨valid,eval,typed⟩ := inputs a step
    rw [source,erase_cons]
    cases res : i.rhs.eval v.data with
    | error err =>
      have overflow : err = .overflow := by
        generalize i.rhs = e at res
        cases e <;> simp [Expr.eval] at res
        split at res <;> simp_all only [Except.error.injEq, reduceCtorEq]
      subst err
      simp [sourceStep,valid,eval,res,Bind.bind,Except.bind]
      exact .overflow
    | ok n =>
      obtain ⟨k,ran,safe,agree⟩ := commit wf a (typed n)
      simpa [sourceStep,valid,eval,res,ran,Pure.pure,Except.pure,Bind.bind,Except.bind] using ih safe agree tail

-- 可直接观察的结果。error 分支保留停止原因。
def observe {α : Type} (read : α → Nat) (r : Except Fault α) : Except Fault Nat :=
  r.map read

theorem observed (wf : NoFuture h) (a : Agree t h v) (pass : check l t xs = some u) :
    observe Heap.acc (source xs h) = observe Values.acc (erase xs v) := by
  have result {r q} (same : Same u r q) : observe Heap.acc r = observe Values.acc q := by
    cases same with
    | done _ agree => exact congrArg Except.ok agree.acc.symm
    | overflow => rfl
  exact result (simulation wf a pass)

theorem from_empty (pass : check l {} xs = some u) (initial : Slot → Nat) :
    Same u (source xs {}) (erase xs ⟨initial,0⟩) := by
  apply simulation (t := {}) _ _ pass
  · intro a s g bad
    cases bad
  · exact ⟨rfl,rfl,by intro x alive; cases alive⟩

theorem prefix_sound {tail : List Cmd} (wf : NoFuture h) (a : Agree t h v)
    (pass : check l t (xs ++ tail) = some u) :
    ∃ mid, check l t xs = some mid ∧ Same mid (source xs h) (erase xs v) := by
  have cut {start : Table} {code : List Cmd} (ok : check l start (code ++ tail) = some u) :
      ∃ mid, check l start code = some mid := by
    induction code generalizing start with
    | nil => exact ⟨start,rfl⟩
    | cons i rest ih =>
      obtain ⟨step,first,next⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨mid,endStep⟩ := ih next
      exact ⟨mid,Option.bind_eq_some_iff.mpr ⟨step,first,endStep⟩⟩
  obtain ⟨mid,ran⟩ := cut pass
  exact ⟨mid,ran,simulation wf a ran⟩

-- 在执行前移除所有 F。表达式保留原有求值次序，即使目的槽随即失效。
def keep : Cmd → Bool
  | .free _ => false
  | _ => true

theorem removed (code : List Cmd) (v : Values) :
    erase (code.filter keep) v = erase code v := by
  induction code generalizing v with
  | nil => rfl
  | cons i rest ih =>
    cases i <;> simp [List.filter_cons,keep,erase,funext ih]

-- 编译入口只接受通过检查的私有标量块。失败时不发出擦除版本。
def compile (l : Loans) (code : List Cmd) : Option (Values → Except Fault Values) :=
  (check l {} code).map fun _ => erase (code.filter keep)

theorem compiled {f : Values → Except Fault Values} (pass : compile l xs = some f) :
    observe Values.acc (f {}) = observe Heap.acc (source xs {}) := by
  obtain ⟨u,typed,rfl⟩ := Option.map_eq_some_iff.mp pass
  rw [removed]
  exact (observed (by intro a s g bad; cases bad)
    (by exact ⟨rfl,rfl,by intro x alive; cases alive⟩) typed).symm

end SHITalgebra.Scalar
