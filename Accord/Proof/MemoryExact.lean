import Accord.Proof.MemoryReady

/-! 对真实执行反推整槽原语的前提。对象占位和活槽分开讨论。
    不给未覆盖的原语作出判断，也不以报错字符串定义失败。 -/
namespace Accord.Run.Entry.Memory
open SHITalgebra NameBalance Physical

def Whole : Accord.Op → Prop
  | .mem .. | .vacant .. | .fresh .. | .acquire .. | .duplicate .. => True
  | _ => False

variable {f g root : Frame} {x y slot n d : Nat} {label : String}
    {i : Owner.Instr} {ms : List Passing} {ps : Array Procedure}

private theorem bound {α β : Type} (a : α) (k : α → Check β) :
    (Except.ok a >>= k) = k a := rfl

private theorem input {v} (ok : popInt f = .ok (v,g)) :
    Scalar f ∧ g.exec = f.exec ∧ g.env = f.env ∧ g.heap = f.heap := by
  cases s : f.stack with
  | nil => simp [popInt,pop,s] at ok; contradiction
  | cons u us =>
    cases u <;> simp [popInt,pop,s] at ok <;> first | contradiction | cases ok; exact ⟨⟨_,_,s⟩,rfl,rfl,rfl⟩

private theorem created (empty : count f x = 0)
    (ok : Run.memory f (.create x slot n) label = .ok g) :
    Scalar f ∧ Room f x ∧ f.heap.data slot = none := by
  obtain ⟨unbound,vac⟩ := count_zero empty
  simp only [Run.memory, List.contains_iff_mem, vac, ↓reduceIte, pure_bind] at ok
  obtain ⟨⟨v,part⟩,pop,res⟩ := bind_ok ok
  obtain ⟨scalar,exec,env,heap⟩ := input pop
  clear ok pop
  refine ⟨scalar,?_,?_⟩
  · intro nz noRoom
    simp [nz,exec,noRoom] at res
    contradiction
  cases occupied : f.heap.data slot with
  | none => rfl
  | some val =>
    simp [env,unbound,heap,Owner.evalWith,Owner.lower,Owner.resolve,execute,Heap.step,occupied] at res
    repeat' first | contradiction | split at res

private theorem placeholder_unbound (one : count f x = 1) (vac : x ∈ f.vacant) : f.env x = none :=
  (count_one one).elim (fun h => False.elim (h.2 vac)) (·.1)

private theorem reading (one : count f x = 1)
    (ok : Run.memory f (.read x) label = .ok g) : x ∉ f.vacant := by
  intro vac
  simp [Run.memory,Owner.evalWith,Owner.lower,Owner.resolve,placeholder_unbound one vac] at ok

private theorem writing (valid : Access.Valid ms f) (one : count f x = 1)
    (ok : Run.memory f (.write x n) label = .ok g) :
    x ∉ f.vacant ∧ Scalar f ∧ Idle f x false := by
  have boundName : f.env x ≠ none := by
    intro no
    cases tasks : f.pending.isEmpty <;> simp [Run.memory,liveSlot,no,tasks] at ok
    · contradiction
    obtain ⟨⟨v,b⟩,pop,res⟩ := bind_ok ok
    simp [Owner.evalWith,Owner.lower,Owner.resolve,(input pop).2.2.1,no] at res
  have here : x ∉ f.vacant := fun mem => boundName (placeholder_unbound one mem)
  obtain ⟨slot,mem⟩ := Option.ne_none_iff_exists'.mp boundName
  have hit : liveSlot f x = .ok slot := by simp [liveSlot,mem,valid.live mem]; rfl
  have quiet : f.pending.any (·.2 == some slot) = false ∧ f.pending.lookup slot = none := by
    by_cases idle : f.pending = []
    · simp [idle]
    have noisy : f.pending.isEmpty = false := by simpa using idle
    cases readers : f.pending.any (·.2 == some slot) <;> cases task : f.pending.lookup slot <;>
      first | exact ⟨rfl,rfl⟩
            | (simp only [Run.memory,noisy,hit,bound,readers,task,↓reduceIte,Option.isSome,
                 Bool.not_false,Bool.true_and,Bool.false_eq_true] at ok; contradiction)
  refine ⟨here,?_,?_⟩
  · cases tasks : f.pending.isEmpty <;>
      simp [Run.memory,tasks,hit,bound,quiet.1,quiet.2] at ok <;>
      obtain ⟨_,pop,_⟩ := bind_ok ok <;> exact (input pop).1
  intro t eq
  rw [mem] at eq
  cases eq
  exact ⟨quiet.1,fun _ => quiet.2⟩

-- 句柄可以换名，借给任务的输入仍须留在原处。
private theorem moving (valid : Access.Valid ms f)
    (src : count f x = 1) (dst : count f y = 0)
    (ok : Run.memory f (.move x y) label = .ok g) : Idle f x true := by
  intro slot mem
  have live : x ∉ f.vacant := by
    intro vac
    rw [placeholder_unbound src vac] at mem
    contradiction
  have hit : liveSlot f x = .ok slot := by simp [liveSlot,mem,valid.live mem]; rfl
  obtain ⟨_,unused⟩ := count_zero dst
  refine ⟨?_,by simp⟩
  cases tasks : f.pending.isEmpty with
  | true => simp [List.isEmpty_iff.mp tasks]
  | false =>
    cases readers : f.pending.any (·.2 == some slot)
    · rfl
    simp [Run.memory,unused,live,tasks,hit,bound,readers] at ok
    contradiction

private theorem released (ok : Run.memory f (.free x) label = .ok g)
    (valid : Access.Valid ms f) (one : count f x = 1) : Idle f x false := by
  intro slot mem
  have live : x ∉ f.vacant := by
    intro vac
    rw [placeholder_unbound one vac] at mem
    contradiction
  have clear := Tasks.clear ok (by simpa using live) mem (valid.live mem)
  constructor
  · apply List.any_eq_false.mpr
    rintro ⟨k,b⟩ inList
    have both := List.any_eq_false.mp clear (k,b) inList
    simp at both
    simpa using both.2
  intro _
  apply List.lookup_eq_none_iff.mpr
  rintro ⟨k,b⟩ inList
  have both := List.any_eq_false.mp clear (k,b) inList
  simp at both
  simpa [ne_comm] using both.1

private theorem required (valid : Access.Valid ms f) (needs : Requires (count f) i)
    (ok : Acceptance.step ps d f (.mem i label) = .ok g) : Eligible f i := by
  cases i with
  | create x s u =>
    simp only [Acceptance.step,executeOp] at ok
    obtain ⟨_,did,_⟩ := bind_ok ok
    exact created needs did
  | read x =>
    simp only [Acceptance.step,executeOp] at ok
    obtain ⟨_,did,_⟩ := bind_ok ok
    exact reading needs did
  | write x u =>
    simp only [Acceptance.step,executeOp] at ok
    obtain ⟨_,did,_⟩ := bind_ok ok
    exact writing valid needs did
  | move x y =>
    simp only [Acceptance.step,executeOp] at ok
    obtain ⟨_,did,_⟩ := bind_ok ok
    exact moving valid needs.2.1 needs.2.2 did
  | free x =>
    obtain ⟨log,release⟩ := releaseChildren_exact f x label
    simp only [Acceptance.step,executeOp,release] at ok
    split at ok
    · rename_i enough
      simp only [bound] at ok
      obtain ⟨_,did,_⟩ := bind_ok ok
      refine ⟨?_,enough⟩
      have idle := released did (ms := ms) ⟨valid.live,valid.unique,valid.outputs⟩ needs
      exact idle
    contradiction

variable {code : CheckedProcedures} {p : Procedure} {pre : List Accord.Op} {op : Accord.Op}

theorem necessary (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f)
    (whole : Whole op) (ok : Acceptance.step code.items d f op = .ok g) : Ready f op := by
  cases op <;> try contradiction
  case mem i label =>
    obtain ⟨valid,needs⟩ := mem_inputs h next before
    exact required valid needs ok
  case vacant => trivial
  case fresh x s label | acquire x s label =>
    have needs := (local_inputs h next before rfl rfl).2
    have empty : count f x = 0 := by
      simpa [Requires,net] using needs [] (.create x s 0) [] rfl
    simp only [Acceptance.step,executeOp] at ok
    obtain ⟨_,made,_⟩ := bind_ok ok
    have req := created empty made
    exact ⟨req.1,req.2.1⟩
  case duplicate x y slot src label =>
    obtain ⟨valid,needs⟩ := local_inputs h next before rfl rfl
    have one : count f x = 1 := by
      simpa [Requires,net] using needs [] (.read x) [.create y slot 0] rfl
    have dst : count f y = 0 := by
      simpa [Requires,net,change] using needs [.read x] (.create y slot 0) [] rfl
    intro live
    obtain ⟨mid,take,_,env,vac,cap,_⟩ := read before.last.toWithin valid one live src
    simp [Acceptance.step,executeOp,Run.duplicate,live,take,bound] at ok
    have empty : count mid y = 0 := by simp only [count,env,vac]; exact dst
    intro nz
    rw [← cap]
    exact (created empty ok).2.1 nz

/-- 在确实已走到的整槽指令处，给出的条件既必要又充分。 -/
theorem succeeds_iff (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f)
    (whole : Whole op) :
    (∃ g, Acceptance.step code.items d f op = .ok g) ↔ Ready f op :=
  ⟨fun ⟨_,ok⟩ => necessary h next before whole ok,progress h next before⟩

theorem fails_iff (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f)
    (whole : Whole op) :
    (∃ e, Acceptance.step code.items d f op = .error e) ↔ ¬Ready f op := by
  rw [← succeeds_iff h next before whole]
  cases Acceptance.step code.items d f op <;> simp

end Accord.Run.Entry.Memory
