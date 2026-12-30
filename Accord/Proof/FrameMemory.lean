import Accord.Proof.AccessState
import Accord.IR.Activation
import Accord.Proof.QuotaMemory
import Accord.Proof.NameBalance
import Accord.Proof.SlotCoverage

/-! 解释器的实际槽和腾空记录。创建使用指令给出的实际槽（可以已重新选过），
    只有释放活对象时才推进世代，未激活列只转移其名字。 -/
namespace Accord.Run
open SHITalgebra Physical NameBalance

namespace Access

def Allowed (ms : List Passing) : Owner.Instr → Prop
  | .read _ => True
  | .move x y => Lower.canWrite ms x ∧ Lower.canWrite ms y
  | .create x .. | .write x _ | .free x => Lower.canWrite ms x

def Memory (f g : Frame) (i : Owner.Instr) :=
  ∀ ⦃ms⦄, Valid ms f → Allowed ms i → Keeps ms f g

end Access

namespace Physical

theorem pop_length {f g v} (ok : pop f = .ok (v,g)) :
    g.stack.length + 1 = f.stack.length := by
  unfold pop at ok
  split at ok
  · cases ok
    rename_i eq
    rw [eq]
    rfl
  · contradiction

theorem int_length {f g v} (ok : popInt f = .ok (v,g)) :
    g.stack.length + 1 = f.stack.length := by
  unfold popInt at ok
  obtain ⟨⟨s,r⟩,one,rest⟩ := bind_ok ok
  cases s <;> first | contradiction | cases rest; exact pop_length one

/-- 成功执行后供下一次调用使用的物理帧信息。空占位移动和释放
    不改名表，创建仍使用实际选定的槽。 -/
structure MemoryShape (f g : Frame) (i : Owner.Instr) : Prop where
  vars : g.vars = f.vars
  env : match i with
    | .create x s _ => g.env = put f.env x (some s)
    | .move x y => g.env = f.env ∨ g.env = Owner.transfer f.env x y
    | .free x => g.env = f.env ∨ g.env = put f.env x none
    | .write .. | .read .. => g.env = f.env
  stack : match i with
    | .create .. | .write .. => g.stack.length + 1 = f.stack.length
    | .read .. => g.stack.length = f.stack.length + 1
    | _ => g.stack = f.stack
  bundle : g.bundle = f.bundle
  result : g.result = f.result
  holes : ∀ ⦃j⦄, j ∈ g.vacant → j ∈ f.vacant ∨ j ∈ Activation.moved f.vacant i
  store : Covers f g (Guard f i)
  balance : Quota.Permitted i → Quota.Balance f g

end Physical

namespace Tracked
variable {a f g : Frame}

private theorem ok_bind {α β} (x : α) (k : α → Check β) : (Except.ok x >>= k) = k x := rfl

private theorem logged {test : Prop} [Decidable test] {start i}
    (h : Tracked a f ∧ Delta start f i ∧ Access.Memory start f i ∧ MemoryShape start f i)
    (pass : pure (f := Check) (if test then compact f else f) = Except.ok g) :
    Tracked a g ∧ Delta start g i ∧ Access.Memory start g i ∧ MemoryShape start g i := by
  cases pass
  split
  · rw [compact_eq h.1.toWithin]
    exact ⟨h.1.same rfl rfl rfl rfl rfl rfl,h.2.1,(fun _ hf w => by
      have step := h.2.2.1 hf w
      exact step.trans (step.valid.same rfl rfl rfl rfl)),
      by cases i <;> exact ⟨h.2.2.2.vars,h.2.2.2.env,h.2.2.2.stack,h.2.2.2.bundle,h.2.2.2.result,
        (fun _ m => h.2.2.2.holes m),h.2.2.2.store.trans (.same rfl rfl rfl rfl),
        fun ok => (h.2.2.2.balance ok).trans (.same rfl rfl rfl rfl)⟩⟩
  · exact h

theorem install (h : Tracked a f) {x s n : Nat}
    (env : g.env = put f.env x (some s)) (data : g.heap.data = put f.heap.data s (some n))
    (width : g.width = max f.width (max x s + 1))
    (trees : ∀ i, i ≠ s → g.trees[i]? = f.trees[i]?)
    (epoch : g.heap.epoch = f.heap.epoch) (slots : g.released = f.released)
    (host : g.exec.syntaxHost = f.exec.syntaxHost) : Tracked a g := by
  have attached : Attached g.heap g.trees := by
    intro i free
    by_cases eq : i = s
    · simp [data,eq,put] at free
    rw [trees i eq]; apply h.attached
    simpa [data,put,eq] using free
  refine ⟨⟨?_,?_,?_⟩,h.toRecords.same epoch slots,host.trans h.runtime,attached⟩ <;>
    intro i hi <;> rw [width] at hi
  · simp [env,put,show i ≠ x by omega,h.names i (by omega)]
  · simp [data,put,show i ≠ s by omega,h.data i (by omega)]
  · exact epoch ▸ h.epochs i (by omega)

theorem retireSlot (h : Tracked a f) {x s : Nat}
    (live : (f.heap.data s).isSome)
    (env : g.env = put f.env x none) (data : g.heap.data = put f.heap.data s none)
    (width : g.width = f.width) (epoch : g.heap.epoch = put f.heap.epoch s (f.heap.epoch s+1))
    (trees : ∀ i, g.trees[i]? = if s = i then none else f.trees[i]?)
    (slots : g.released = f.released.insert s)
    (host : g.exec.syntaxHost = f.exec.syntaxHost) : Tracked a g := by
  have lt : s < f.width := by
    apply Nat.lt_of_not_ge
    intro bad
    rw [h.data s bad] at live
    contradiction
  have attached : Attached g.heap g.trees := by
    intro i free
    rw [trees]
    split
    · rfl
    rename_i ne
    apply h.attached
    simpa [data,put,Ne.symm ne] using free
  refine ⟨⟨?_,?_,?_⟩,h.toRecords.retire epoch slots,host.trans h.runtime,attached⟩ <;>
    intro i hi <;> rw [width] at hi
  · by_cases same : i = x <;> simp [env,put,same,h.names i hi]
  · simp [data,put,show i ≠ s by omega,h.data i hi]
  · simp [epoch,put,show i ≠ s by omega,h.epochs i hi]

-- memory 只释放根。子树必须在进入这一步之前已经清空。
def Ready (f : Frame) : Owner.Instr → Prop
  | .free x => ∀ s, f.env x = some s → f.trees[s]? = none
  | _ => True

theorem memory_shape {i label} (h : Tracked a f) (ok : Run.memory f i label = .ok g) (ready : Ready f i) :
    Tracked a g ∧ Delta f g i ∧ Access.Memory f g i ∧ MemoryShape f g i := by
  cases i with
  | create x s n =>
    by_cases vac : f.vacant.contains x = true
    · simp only [Run.memory,vac,↓reduceIte] at ok; contradiction
    cases stk : popInt f with
    | error => simp only [Run.memory,vac,stk] at ok; contradiction
    | ok pair =>
      obtain ⟨n',r⟩ := pair
      have len := int_length stk
      have same := popInt_shape stk
      rw [same] at stk
      simp only [Run.memory,vac,Bool.false_eq_true,↓reduceIte,stk,ok_bind,pure_bind] at ok
      repeat' first | contradiction | (refine logged ?_ ok; clear ok) | split at ok
      all_goals
        rename_i ev
        cases binding : f.env x <;> cases empty : f.heap.data s <;>
          simp [Owner.evalWith,Owner.lower,Owner.resolve,binding,execute,Heap.step,empty] at ev
        obtain ⟨rfl,rfl⟩ := ev
        exact ⟨h.install (x := x) (s := s) (n := encode n') rfl rfl rfl (fun _ _ => rfl) rfl rfl rfl,
          (by apply allocated (s := s) <;> first | rfl | exact binding),
          (fun _ hf w => hf.install (n := encode n') w empty rfl rfl rfl rfl (fun _ _ => rfl)),
          ⟨rfl,rfl,len,rfl,rfl,(fun _ z => .inl z),.install binding empty rfl rfl rfl rfl,
            fun _ => .install (v := encode n') empty rfl binding rfl rfl (by
              first
              | rw [ite_eq_right (bne_iff_ne.mp (by assumption : (x != 0) = true))]
                exact ⟨by simpa using ‹¬(f.exec.remaining == some 0) = true›,rfl⟩
              | rw [ite_eq_left (show x = 0 by simpa using ‹¬(x != 0) = true›)])⟩⟩
  | read x =>
    simp only [Run.memory,pure_bind] at ok
    repeat' first | contradiction | (refine logged ?_ ok; clear ok) | split at ok
    all_goals
      rename_i ev
      cases source : f.env x with
      | none => simp [Owner.evalWith,Owner.lower,Owner.resolve,source] at ev
      | some s =>
        cases val : f.heap.data s <;>
          simp [Owner.evalWith,Owner.lower,Owner.resolve,source,execute,Heap.step,Heap.lookup,
            val,Heap.applyAt] at ev
        obtain ⟨rfl,rfl⟩ := ev
        exact ⟨⟨⟨h.names,h.data,h.epochs⟩,h.toRecords.same rfl rfl,h.runtime,h.attached⟩,
          (fun i => (Int.add_zero (count f i)).symm),(fun _ hf _ =>
            hf.untouched rfl hf.outputs (fun _ live => live) (fun _ _ => ⟨rfl,rfl,rfl⟩)),⟨rfl,rfl,rfl,rfl,rfl,(fun _ z => .inl z),.same rfl rfl rfl rfl,fun _ => .same rfl rfl rfl rfl⟩⟩
  | free x =>
    by_cases vac : f.vacant.contains x = true
    · simp only [Run.memory,vac,↓reduceIte] at ok
      cases ok
      exact ⟨h.same rfl rfl rfl rfl rfl rfl,NameBalance.vacant_free rfl rfl (by simpa using vac),
        (fun _ hf _ => hf.same rfl rfl rfl rfl),⟨rfl,.inl rfl,rfl,rfl,rfl,(fun _ z => .inl (List.mem_of_mem_erase z)),.same rfl rfl rfl rfl,fun _ => .same rfl rfl rfl rfl⟩⟩
    have idle := fun {s} => @Tasks.clear f g s x label ok vac
    simp only [Run.memory,vac,Bool.false_eq_true,↓reduceIte,pure_bind] at ok
    split at ok
    all_goals try
      obtain ⟨_,_,rest⟩ := Physical.bind_ok ok
      clear ok
      have ok := rest
    all_goals repeat' first | contradiction | (refine logged ?_ ok; clear ok) | split at ok
    all_goals
      rename_i ev
      cases source : f.env x with
      | none => simp [Owner.evalWith,Owner.lower,Owner.resolve,source] at ev
      | some s =>
        cases val : f.heap.data s <;>
          simp [Owner.evalWith,Owner.lower,Owner.resolve,source,execute,Heap.step,Heap.lookup,
            val,Heap.applyAt] at ev
        obtain ⟨rfl,rfl⟩ := ev
        refine ⟨?_,withdrawn rfl rfl source,(fun _ hf w => hf.retire w source rfl rfl
          (fun i ne => by simp [put,ne]) rfl (fun _ _ => rfl)),⟨rfl,.inr rfl,rfl,rfl,rfl,(fun _ z => .inl z),
            .remove source (fun safe e => safe (e ▸ source)) rfl rfl (by
              intro j ne; simp [put,ne]) rfl (idle source (by simp [val])),
          fun _ => .retire val rfl source rfl rfl (by
            first
            | rw [ite_eq_right (bne_iff_ne.mp (by assumption : (x != 0) = true))]
            | rw [ite_eq_left (show x = 0 by simpa using ‹¬(x != 0) = true›)])⟩⟩
        refine h.retireSlot (x := x) (s := s) (by simp [val]) rfl rfl rfl rfl ?_ (by simp) rfl
        intro i
        split
        · subst i; exact ready s source
        · rfl
  | move x y =>
    by_cases dest : f.vacant.contains y = true
    · simp only [Run.memory,dest,↓reduceIte] at ok; contradiction
    by_cases vac : f.vacant.contains x = true
    · simp only [Run.memory,dest,vac,Bool.false_eq_true,↓reduceIte] at ok
      split at ok
      · contradiction
      cases ok
      refine ⟨h.same rfl rfl rfl rfl rfl rfl,?_,(fun _ hf _ => hf.same rfl rfl rfl rfl),
        ⟨rfl,.inl rfl,rfl,rfl,rfl,?holes,.same rfl rfl rfl rfl,fun _ => .same rfl rfl rfl rfl⟩⟩
      case holes =>
        intro i z
        rcases List.mem_cons.mp z with rfl | tail
        · exact .inr (by simp [Activation.moved,Activation.inheritFrom,List.contains_iff_mem.mp vac])
        exact .inl (List.mem_of_mem_erase tail)
      intro i
      have mem : x ∈ f.vacant := by simpa using vac
      simp only [count,vacant_add,vacant_drop mem,change]
      omega
    simp only [Run.memory,dest,vac,Bool.false_eq_true,↓reduceIte,pure_bind] at ok
    split at ok
    all_goals try
      obtain ⟨_,_,rest⟩ := Physical.bind_ok ok
      clear ok
      have ok := rest
    all_goals repeat' first | contradiction | (refine logged ?_ ok; clear ok) | split at ok
    all_goals
      rename_i ev
      cases src : f.env x <;> cases dst : f.env y <;>
        simp [Owner.evalWith,Owner.lower,Owner.resolve,src,dst,execute] at ev
      obtain ⟨rfl,rfl⟩ := ev
      refine ⟨?_,?_,(fun _ hf w => hf.move w.1 w.2 rfl rfl rfl rfl),⟨rfl,.inr rfl,rfl,rfl,rfl,(fun _ z => .inl z),
        .transfer (x := x) (y := y) rfl rfl rfl rfl,fun ok =>
            .same (by simp [Owner.transfer,Owner.swap,Ne.symm ok.1,Ne.symm ok.2]) rfl rfl rfl⟩⟩
      case refine_2 =>
        intro i
        have lo : Owner.resolve f.env (.move x y) = some (Owner.transfer f.env x y,[]) := by
          simp [Owner.resolve,src,dst]
        simp only [count,resolved lo]
        omega
      have small : x < f.width := by
        apply Nat.lt_of_not_ge
        intro bad
        rw [h.names x bad] at src
        contradiction
      refine ⟨⟨?_,fun i hi => h.data i (Nat.le_trans (Nat.le_max_left _ _) hi),
        fun i hi => h.epochs i (Nat.le_trans (Nat.le_max_left _ _) hi)⟩,
        h.toRecords.same rfl rfl,h.runtime,h.attached⟩
      intro i hi
      change max f.width (y+1) ≤ i at hi
      simp [Owner.transfer,Owner.swap,Nat.ne_of_gt (Nat.lt_of_lt_of_le small (Nat.le_trans (Nat.le_max_left _ _) hi)),
        show i ≠ y by omega,h.names i (by omega)]
  | write x value =>
    cases stk : popInt f with
    | error =>
      simp only [Run.memory,pure_bind,stk] at ok
      split at ok
      · obtain ⟨_,_,rest⟩ := Physical.bind_ok ok
        repeat' first | contradiction | split at rest
      · contradiction
    | ok pair =>
      obtain ⟨n,r⟩ := pair
      have len := int_length stk
      rw [popInt_shape stk] at stk
      simp only [Run.memory,stk,ok_bind,pure_bind] at ok
      split at ok
      all_goals try
        obtain ⟨_,_,rest⟩ := Physical.bind_ok ok
        clear ok
        have ok := rest
      all_goals repeat' first | contradiction | (refine logged ?_ ok; clear ok) | split at ok
      all_goals
        rename_i ev
        cases src : f.env x with
        | none => simp [Owner.evalWith,Owner.lower,Owner.resolve,src] at ev
        | some s =>
          cases val : f.heap.data s <;>
            simp [Owner.evalWith,Owner.lower,Owner.resolve,src,execute,Heap.step,Heap.lookup,
              val,Heap.applyAt] at ev
          obtain ⟨rfl,rfl⟩ := ev
          refine ⟨?_,fun i => (Int.add_zero (count f i)).symm,?_,⟨rfl,rfl,len,rfl,rfl,(fun _ z => .inl z),
            .update src (fun safe e => safe (e ▸ src)) rfl rfl rfl rfl,
            fun _ => .update (w := encode n) val rfl rfl rfl rfl⟩⟩
          case refine_2 =>
            intro ms hf w
            refine hf.untouched rfl hf.outputs ?_ ?_
            · intro i live
              by_cases eq : i = s
              · simp [put,eq]
              · simpa [put,eq] using live
            · intro i p
              exact ⟨by simp [put,p.ne w src],rfl,rfl⟩
          refine ⟨⟨h.names,?_,h.epochs⟩,h.toRecords.same rfl rfl,h.runtime,?_⟩
          case refine_2 =>
            intro i empty
            apply h.attached
            by_cases eq : i = s
            · simp [eq,put] at empty
            · simpa [put,eq] using empty
          intro i hi
          change f.width ≤ i at hi
          have ne : i ≠ s := by
            rintro rfl
            rw [h.data i hi] at val
            contradiction
          simp [put,ne,h.data i hi]

theorem memory_access {i label} (h : Tracked a f) (ok : Run.memory f i label = .ok g) (ready : Ready f i) :
    Tracked a g ∧ Delta f g i ∧ Access.Memory f g i := by
  obtain ⟨ht,d,m,_⟩ := h.memory_shape ok ready
  exact ⟨ht,d,m⟩

theorem memory_exact {i label} (h : Tracked a f) (ok : Run.memory f i label = .ok g) (ready : Ready f i) :
    Tracked a g ∧ Delta f g i :=
  let step := h.memory_access ok ready
  ⟨step.1,step.2.1⟩

theorem memory {i label} (h : Tracked a f) (ok : Run.memory f i label = .ok g) (ready : Ready f i) :
    Tracked a g := (h.memory_exact ok ready).1

theorem children_exact {id label} (h : Tracked a f) (ok : releaseChildren f id label = .ok g) :
    Tracked a g ∧ Ready g (.free id) ∧ Steps f g [] := by
  obtain ⟨_,eq⟩ := releaseChildren_exact f id label
  cases bind : f.env id with
  | none =>
    simp [bind,Stored.objects] at eq
    rw [eq] at ok
    cases ok
    exact ⟨h.same rfl rfl rfl rfl rfl rfl,by simp [Ready,bind],.same rfl rfl⟩
  | some s =>
    cases parts : f.trees[s]? with
    | none =>
      simp [bind,parts,Stored.objects] at eq
      rw [eq] at ok
      cases ok
      exact ⟨h.same rfl rfl rfl rfl rfl rfl,by simp only [Ready,bind,Option.some.injEq]; rintro _ rfl; exact parts,.same rfl rfl⟩
    | some xs =>
      simp only [bind,parts,Option.bind_some] at eq
      rw [eq] at ok
      split at ok
      · cases ok
        exact ⟨h.changeTrees (h.attached.erase s) rfl rfl rfl rfl rfl,by simp [Ready,bind],.same rfl rfl⟩
      · contradiction

theorem children {id label} (h : Tracked a f) (ok : releaseChildren f id label = .ok g) :
    Tracked a g ∧ Ready g (.free id) :=
  ⟨(h.children_exact ok).1,(h.children_exact ok).2.1⟩

theorem duplicate_exact {src x fromLabel label} (h : Tracked a f)
    (ok : Run.duplicate f src x fromLabel label = .ok g) (hint : Nat) :
    Tracked a g ∧ Steps f g [.read src,.create x hint 0] := by
  unfold Run.duplicate at ok
  split at ok
  · cases ok
    refine ⟨h.same rfl rfl rfl rfl rfl rfl,?_⟩
    intro i
    simp [count,net,change,vacant_add,Int.add_assoc]
  obtain ⟨r,read,create⟩ := bind_ok ok
  obtain ⟨hr,held⟩ := h.memory_exact read trivial
  obtain ⟨hg,made⟩ := hr.memory_exact create trivial
  have same : Delta r g (.create x hint 0) := made
  exact ⟨hg,held.single.append same.single⟩

theorem duplicate {src x fromLabel label} (h : Tracked a f)
    (ok : Run.duplicate f src x fromLabel label = .ok g) : Tracked a g :=
  (h.duplicate_exact ok 0).1

end Tracked
end Accord.Run
