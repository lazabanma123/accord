import Accord.Proof.OpInputs
import Accord.Proof.TreeCleanup
import Accord.IR.Fresh

/-! 整槽操作的进展。真实前缀保证了源名、目标名、活槽和可选的新槽。
    额外条件只描述当前指令实际用到的标量、占位、任务、固定槽与预算。
    此处没有假定下一步成功，也没有把中断当作程序成功返回。 -/
namespace Accord.Run.Entry
open SHITalgebra NameBalance

namespace Memory

variable {f : Frame} {x y slot : Nat} {ms : List Passing}
    {ps : Array Procedure} {d : Nat} {label : String}

def Scalar (f : Frame) := ∃ n vs, f.stack = .scalar n :: vs

-- 移动任务句柄本身不等于提前等待，但任务借用的输入不能移走。
def Idle (f : Frame) (x : Nat) (moving : Bool) :=
  ∀ s, f.env x = some s → f.pending.any (·.2 == some s) = false ∧
    (moving = false → f.pending.lookup s = none)

def Room (f : Frame) (x : Nat) := x ≠ 0 → f.exec.remaining ≠ some 0

def CleanupFits (f : Frame) (x : Nat) :=
  Stored.objects (((f.env x).bind fun s => f.trees[s]?).getD #[]).toList ≤ f.exec.fuel

private theorem active (valid : Access.Valid ms f) (one : count f x = 1)
    (used : x ∉ f.vacant) : ∃ s v, f.env x = some s ∧ f.heap.data s = some v := by
  rcases count_one one with ⟨live,_⟩ | ⟨_,vac⟩
  · obtain ⟨s,e⟩ := Option.isSome_iff_exists.mp live
    obtain ⟨v,b⟩ := Option.isSome_iff_exists.mp (valid.live e)
    exact ⟨s,v,e,b⟩
  exact False.elim (used (List.count_pos_iff.mp (by omega)))

private theorem create (empty : count f x = 0) (free : f.heap.data slot = none)
    (scalar : Scalar f) (room : Room f x) (n : Nat) (label : String) :
    ∃ g, Run.memory f (.create x slot n) label = .ok g := by
  obtain ⟨unbound,vac⟩ := count_zero empty
  obtain ⟨k,vs,stk⟩ := scalar
  by_cases root : x = 0
  · subst x
    simp [Run.memory,popInt,pop,stk,vac,unbound,free,Owner.evalWith,Owner.lower,Owner.resolve,execute,Heap.step]
    exact ⟨_,rfl⟩
  simp [Run.memory,popInt,pop,stk,vac,unbound,free,root,room root,
    Owner.evalWith,Owner.lower,Owner.resolve,execute,Heap.step]
  exact ⟨_,rfl⟩

private theorem read (within : Within f) (valid : Access.Valid ms f) (one : count f x = 1)
    (used : x ∉ f.vacant) (label : String) :
    ∃ g, Run.memory f (.read x) label = .ok g ∧
      Within g ∧ g.env = f.env ∧ g.vacant = f.vacant ∧
      g.exec.remaining = f.exec.remaining ∧ Scalar g := by
  obtain ⟨s,v,env,data⟩ := active valid one used
  simp [Run.memory,env,data,Owner.evalWith,Owner.lower,Owner.resolve,execute,Heap.step,Heap.lookup]
  split
  · rw [compact_eq]
    · exact ⟨_,rfl,⟨within.names,within.data,within.epochs⟩,rfl,rfl,rfl,_,_,rfl⟩
    · exact ⟨within.names,within.data,within.epochs⟩
  · exact ⟨_,rfl,⟨within.names,within.data,within.epochs⟩,rfl,rfl,rfl,_,_,rfl⟩

private theorem move (valid : Access.Valid ms f) (src : count f x = 1)
    (dst : count f y = 0) (hold : Idle f x true) (label : String) :
    ∃ g, Run.memory f (.move x y) label = .ok g := by
  obtain ⟨empty,unused⟩ := count_zero dst
  by_cases vac : x ∈ f.vacant
  · simp [Run.memory,vac,empty,unused]; exact ⟨_,rfl⟩
  obtain ⟨s,v,env,data⟩ := active valid src vac
  have quiet := (hold s env).1
  cases tasks : f.pending.isEmpty <;>
    simp [Run.memory,vac,unused,empty,tasks,liveSlot,env,data,quiet,
      Owner.evalWith,Owner.lower,Owner.resolve,execute] <;>
    exact ⟨_,rfl⟩

private theorem write (valid : Access.Valid ms f) (src : count f x = 1)
    (used : x ∉ f.vacant) (hold : Idle f x false) (scalar : Scalar f) (n : Nat) (label : String) :
    ∃ g, Run.memory f (.write x n) label = .ok g := by
  obtain ⟨s,v,env,data⟩ := active valid src used
  obtain ⟨quiet,safe⟩ := hold s env
  obtain ⟨k,vs,stk⟩ := scalar
  cases tasks : f.pending.isEmpty <;>
    simp [Run.memory,popInt,pop,stk,tasks,liveSlot,env,data,quiet,safe rfl,
      Owner.evalWith,Owner.lower,Owner.resolve,execute,Heap.step,Heap.lookup] <;>
    exact ⟨_,rfl⟩

private theorem free (valid : Access.Valid ms f) (src : count f x = 1)
    (hold : Idle f x false) (label : String) :
    ∃ g, Run.memory f (.free x) label = .ok g := by
  by_cases vac : x ∈ f.vacant
  · simp [Run.memory,vac]; exact ⟨_,rfl⟩
  obtain ⟨s,v,env,data⟩ := active valid src vac
  obtain ⟨quiet,safe⟩ := hold s env
  cases tasks : f.pending.isEmpty <;>
    simp [Run.memory,vac,tasks,liveSlot,env,data,quiet,safe rfl,
      Owner.evalWith,Owner.lower,Owner.resolve,execute,Heap.step,Heap.lookup] <;>
    split <;> exact ⟨_,rfl⟩

def Eligible (f : Frame) : Owner.Instr → Prop
  | .create x s _ => Scalar f ∧ Room f x ∧ f.heap.data s = none
  | .read x => x ∉ f.vacant
  | .write x _ => x ∉ f.vacant ∧ Scalar f ∧ Idle f x false
  | .move x _ => Idle f x true
  | .free x => Idle f x false ∧ CleanupFits f x

theorem mem {i : Owner.Instr} (within : Within f) (valid : Access.Valid ms f)
    (requires : Requires (count f) i) (ready : Eligible f i) :
    ∃ g, Acceptance.step ps d f (.mem i label) = .ok g := by
  cases i with
  | create x s n =>
    obtain ⟨g,ok⟩ := create requires ready.2.2 ready.1 ready.2.1 n label
    simp [Acceptance.step,executeOp,ok]
  | read x =>
    obtain ⟨g,ok,_⟩ := read within valid (x := x) requires ready label
    simp [Acceptance.step,executeOp,ok]
  | move x y =>
    obtain ⟨g,ok⟩ := move valid (x := x) (y := y) requires.2.1 requires.2.2 ready label
    simp [Acceptance.step,executeOp,ok]
  | write x n =>
    obtain ⟨g,ok⟩ := write valid (x := x) requires ready.1 ready.2.2 ready.2.1 n label
    simp [Acceptance.step,executeOp,ok]
  | free x =>
    obtain ⟨log,ok⟩ := releaseChildren_exact f x label
    have fuel := ready.2
    unfold CleanupFits at fuel
    rw [ite_eq_left fuel] at ok
    simp [Acceptance.step,executeOp,ok]
    rw [show ∀ g : Frame, (do
      let u ← Except.ok g
      Run.memory u (.free x) label) = Run.memory g (.free x) label by intro; rfl]
    apply free (ms := ms)
    · exact ⟨valid.live,valid.unique,valid.outputs⟩
    · exact requires
    · exact ready.1

private theorem fresh (within : Within f) (empty : count f x = 0)
    (scalar : Scalar f) (room : Room f x) (label : String) :
    ∃ g, Run.memory f (.create x (freeSlot f) 0) label = .ok g :=
  create empty (first_free f (within.data _ (Nat.le_refl _))).1 scalar room 0 label

private theorem duplicate (within : Within f) (valid : Access.Valid ms f)
    (one : count f x = 1) (empty : count f y = 0)
    (room : x ∉ f.vacant → Room f y) (src label : String) :
    ∃ g, Run.duplicate f x y src label = .ok g := by
  by_cases vac : x ∈ f.vacant
  · simp [Run.duplicate,vac]; exact ⟨_,rfl⟩
  obtain ⟨mid,ok,bound,env,holes,cap,scalar⟩ := read within valid one vac src
  have target : count mid y = 0 := by simp only [count,env,holes]; exact empty
  have alloc : Room mid y := fun nz => by rw [cap]; exact room vac nz
  simp [Run.duplicate,vac,ok]
  exact fresh bound target scalar alloc label

/-- 未列出的指令不由本定理覆盖。占位的移动和撤销不用读载荷。 -/
def Ready (f : Frame) : Op → Prop
  | .mem i _ => Eligible f i
  | .vacant .. => True
  | .fresh x .. | .acquire x .. => Scalar f ∧ Room f x
  | .duplicate x y .. => x ∉ f.vacant → Room f y
  | _ => False

variable {code : CheckedProcedures} {p : Procedure} {root : Frame} {n : Nat}
    {pre : List Op} {op : Op}

/-- 包括只创建占位的指令、动态选槽以及复制。固定槽的 create 单独要求空槽。 -/
theorem progress (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f)
    (ready : Ready f op) :
    ∃ g, Acceptance.step code.items d f op = .ok g := by
  have within := before.last.toWithin
  cases op <;> try contradiction
  case mem i label =>
    obtain ⟨valid,needs⟩ := mem_inputs h next before
    exact mem within valid needs ready
  case vacant x slot =>
    have needs := (local_inputs h next before rfl rfl).2
    have free : count f x = 0 := by
      simpa [Requires,net] using needs [] (.create x slot 0) [] rfl
    obtain ⟨env,vac⟩ := count_zero free
    simp [Acceptance.step,executeOp,env,vac]
    exact ⟨_,rfl⟩
  case fresh x slot label | acquire x slot label =>
    have needs := (local_inputs h next before rfl rfl).2
    have empty : count f x = 0 := by
      simpa [Requires,net] using needs [] (.create x slot 0) [] rfl
    obtain ⟨g,ok⟩ := fresh within empty ready.1 ready.2 label
    simp [Acceptance.step,executeOp,ok]
  case duplicate x y slot src label =>
    obtain ⟨valid,needs⟩ := local_inputs h next before rfl rfl
    have one : count f x = 1 := by
      simpa [Requires,net] using needs [] (.read x) [.create y slot 0] rfl
    have dst : count f y = 0 := by
      simpa [Requires,net,change] using needs [.read x] (.create y slot 0) [] rfl
    obtain ⟨g,ok⟩ := duplicate within valid one dst ready src label
    simp [Acceptance.step,executeOp,ok]

end Memory
end Accord.Run.Entry
