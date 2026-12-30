import Accord.Proof.FieldBalance
import Accord.Proof.AccessCells
import Accord.IR.CallStack
import Accord.Proof.Changes

/-! 追踪普通变量和默认堆。成功的字段移交保留旧变量，只有普通列
    写入新值。空列依然占用一列，不能把它当成已经写好的变量。 -/
namespace Accord.Run.Entry
open SHITalgebra Physical FrameInputs

variable {f g a : Frame} {ids more : List Nat}

structure Delivered (f g : Frame) (ids : List Nat) : Prop where
  vars : ∀ ⦃i⦄, i ∈ f.vars ∨ i ∈ ids → i ∈ g.vars
  stack : g.stack = f.stack
  result : g.result = f.result

theorem Delivered.same (v : g.vars = f.vars) (s : g.stack = f.stack) (value : g.result = f.result) :
    Delivered f g [] := ⟨by simp [v],s,value⟩

theorem Delivered.insert {i v} (hit : g.vars = f.vars.insert i v)
    (s : g.stack = f.stack) (value : g.result = f.result) : Delivered f g [i] := by
  refine ⟨?_,s,value⟩
  intro j mem
  rw [hit,Std.HashMap.mem_insert]
  rcases mem with old|new
  · exact .inr old
  simp only [List.mem_singleton] at new
  exact .inl (beq_iff_eq.mpr new.symm)

theorem Delivered.trans (l : Delivered f g ids) (r : Delivered g a more) :
    Delivered f a (ids ++ more) := by
  refine ⟨?_,r.stack.trans l.stack,r.result.trans l.result⟩
  intro i mem
  rw [List.mem_append,← or_assoc] at mem
  exact r.vars (mem.imp_left (fun k => l.vars k))

structure Cells (f g : Frame) (ids : List Nat) (holes : List Nat := []) : Prop extends Delivered f g ids where
  base : f.env 0 = some 0 → g.env 0 = some 0
  bundle : g.bundle = f.bundle
  store : Covers f g
  effect : Changes f g ids holes

theorem Cells.same (v : g.vars = f.vars) (e : g.env = f.env) (t : g.stack = f.stack)
    (b : g.bundle = f.bundle) (data : g.heap.data = f.heap.data) (epochs : g.heap.epoch = f.heap.epoch)
    (tasks : g.pending = f.pending) (value : g.result = f.result) (vac : g.vacant = f.vacant) :
    Cells f g [] := ⟨.same v t value,by rw [e]; exact id,b,.same e data epochs tasks,.same v vac⟩

theorem Cells.insert {i v} (hit : g.vars = f.vars.insert i v)
    (e : g.env = f.env) (t : g.stack = f.stack)
    (b : g.bundle = f.bundle) (data : g.heap.data = f.heap.data) (epochs : g.heap.epoch = f.heap.epoch)
    (tasks : g.pending = f.pending) (value : g.result = f.result) (vac : g.vacant = f.vacant) : Cells f g [i] :=
  ⟨.insert hit t value,by rw [e]; exact id,b,.same e data epochs tasks,.insert hit (by simp) vac⟩

theorem Cells.trans {xs ys} (l : Cells f g ids xs) (r : Cells g a more ys) :
    Cells f a (ids ++ more) (xs ++ ys) :=
  ⟨l.toDelivered.trans r.toDelivered,fun h => r.base (l.base h),r.bundle.trans l.bundle,
    l.store.trans r.store,l.effect.trans r.effect⟩

private theorem part {slot root x v} (ok : sealField f slot root x = .ok (v,g)) :
    Cells f g [] := by
  unfold sealField at ok
  obtain ⟨s,src,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  cases rest
  have used := (live_ok src).1
  have neSlot : 0 ≠ s := by rintro rfl; simp_all
  refine ⟨.same rfl rfl rfl,?_,rfl,
    .remove used (fun _ => neSlot) rfl rfl (by intro j ne; simp [put,ne]) rfl (by
      unfold Tasks.Clear
      apply Bool.eq_false_iff.mpr
      assumption),.same rfl rfl⟩
  intro heap
  have ne : 0 ≠ x := by
    rintro rfl
    rw [heap] at used
    cases used
    simp_all
  simp [put,ne,heap]

theorem packed {root fields} (ok : sealCell f root fields = .ok g) : Cells f g [] := by
  unfold sealCell at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  split at rest
  · contradiction
  obtain ⟨⟨b,_⟩,fold,eq⟩ := bind_ok rest
  cases eq
  suffices h : Cells f b [] from ⟨⟨fun _ m => h.vars m,h.stack,h.result⟩,h.base,h.bundle,⟨h.store.hidden,h.store.jobs,h.store.root⟩,h.effect.relocate rfl rfl rfl rfl⟩
  refine fold_ok (fun z : Frame × Array Stored => Cells f z.1 [])
    (.same rfl rfl rfl rfl rfl rfl rfl rfl rfl) fold ?_
  rintro ⟨id,ty⟩ _ ⟨b,parts⟩ hb t one
  dsimp only at one
  split at one
  · split at one
    · cases one; exact hb
    · contradiction
  split at one
  · cases one; exact ⟨⟨fun _ m => hb.vars m,hb.stack,hb.result⟩,hb.base,hb.bundle,⟨hb.store.hidden,hb.store.jobs,hb.store.root⟩,
      ⟨(fun _ ne => hb.effect.stable ne),(fun _ mem => hb.effect.vacant (List.mem_of_mem_erase mem))⟩⟩
  obtain ⟨⟨_,_⟩,field,eq⟩ := bind_ok one
  cases eq
  exact hb.trans (part field)

private abbrev Parts := Frame × Subarray Stored

private theorem unpackFold {fields : List (Nat × Ty)}
    {step : Nat × Ty → Parts → Check (ForInStep Parts)} {p r : Parts}
    (len : p.2.size = fields.length) (ok : forIn fields p step = .ok r)
    (next : ∀ x ty z t n, z.2.size = n+1 → step (x,ty) z = .ok t →
      ∃ q : Parts, t = .yield q ∧ q.2.size = n ∧ Cells z.1 q.1 (columns [(x,ty)]) (ResultPorts.owners [(x,ty)])) :
    Cells p.1 r.1 (columns fields) (ResultPorts.owners fields) := by
  induction fields generalizing p with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    exact .same rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | cons x fields ih =>
    obtain ⟨x,ty⟩ := x
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := bind_ok ok
    obtain ⟨q,rfl,num,start⟩ := next x ty p t _ len one
    rw [← show ResultPorts.owners [(x,ty)] ++ ResultPorts.owners fields = ResultPorts.owners ((x,ty)::fields) by
      unfold ResultPorts.owners; exact (List.filterMap_append ..).symm]
    exact (show columns [(x,ty)] ++ columns fields = columns ((x,ty)::fields) by
      unfold columns; exact (List.filterMap_append ..).symm) ▸ start.trans (ih num rest)

theorem unpacked {root fields} (ok : openCell f root fields = .ok g) :
    Cells f g (columns fields) (ResultPorts.owners fields) := by
  unfold openCell at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  rename_i parts valid len
  obtain ⟨⟨b,tail⟩,loop,eq⟩ := bind_ok rest
  cases eq
  suffices h : Cells {f with trees := f.trees.erase s} b (columns fields) (ResultPorts.owners fields) from
    ⟨⟨fun _ m => h.vars m,h.stack,h.result⟩,h.base,h.bundle,⟨h.store.hidden,h.store.jobs,h.store.root⟩,h.effect.relocate rfl rfl rfl rfl⟩
  refine unpackFold ?_ loop ?_
  · show (Std.toStream parts : Subarray Stored).size = fields.length
    simp [Std.toStream,Subarray.size_eq,beq_iff_eq.mp len]
  rintro x ty ⟨u,xs⟩ t n size hit
  obtain ⟨val,ys,front,num⟩ := NameBalance.next_part xs size
  dsimp only at hit
  rw [front] at hit
  dsimp only at hit
  cases val <;> dsimp only at hit
  all_goals repeat' first | contradiction | split at hit
  all_goals
    have free : ¬ ((u.env x).isSome || u.vacant.contains x) = true := by assumption
    simp at free
    first
    | (have mode : (ty.resource == !false) = true := by assumption
       simp at mode)
    | (have mode : (ty.resource == !true) = true := by assumption
       simp at mode)
    cases hit
    refine ⟨_,rfl,num,?_⟩
    simp [columns,ResultPorts.owners,mode]
    first
    | exact .same rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | exact .insert rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | exact ⟨.same rfl rfl rfl,(fun h => h),rfl,.same rfl rfl rfl rfl,.add rfl (by simp) rfl⟩
    | rename_i step _
      cases empty : u.heap.data (freeSlot u) <;> simp [Heap.step,empty] at step
      cases step
      refine ⟨.same rfl rfl rfl,?_,rfl,.install free.1 empty rfl rfl rfl rfl,.same rfl rfl⟩
      intro heap
      have ne : 0 ≠ x := by rintro rfl; simp [heap] at free
      simp [put,ne,heap]

theorem elements {op l} (ok : Run.elements f op l = .ok g) :
    Cells f g (writes (.elements op l)) (Activation.added f.vacant (.elements op l)) := by
  unfold Run.elements at ok
  split at ok
  rename_i block offset what
  split at ok
  all_goals try contradiction
  obtain ⟨i,src,rest⟩ := bind_ok ok
  clear ok
  cases op <;> dsimp only at rest what <;> cases what
  case relocate.refl =>
    split at rest
    all_goals try contradiction
    obtain ⟨_,_,eq⟩ := bind_ok rest
    repeat' first | contradiction | split at eq
    cases eq; exact .same rfl rfl rfl rfl rfl rfl rfl rfl rfl
  case get.refl =>
    repeat' first | contradiction | split at rest
    cases rest; exact .insert rfl rfl rfl rfl rfl rfl rfl rfl rfl
  case set.refl | swapLast.refl =>
    repeat' first | contradiction | split at rest
    cases rest; exact .same rfl rfl rfl rfl rfl rfl rfl rfl rfl
  case append.refl =>
    repeat' first | contradiction | split at rest
    obtain ⟨b,one,eq⟩ := bind_ok rest
    have h := packed one
    cases bs : b.trees[i]? with
    | none => rw [bs] at eq; contradiction
    | some xs =>
      rw [bs] at eq
      obtain ⟨_|⟨_,_|_⟩⟩ := xs
      · contradiction
      · cases eq; exact ⟨⟨fun _ m => h.vars m,h.stack,h.result⟩,h.base,h.bundle,⟨h.store.hidden,h.store.jobs,h.store.root⟩,h.effect.relocate rfl rfl rfl rfl⟩
      · contradiction
  case take.refl =>
    repeat' first | contradiction | split at rest
    all_goals
      obtain ⟨b,one,eq⟩ := bind_ok rest
      have h := unpacked one
      cases eq; exact ⟨⟨fun _ m => h.vars m,h.stack,h.result⟩,h.base,h.bundle,⟨h.store.hidden,h.store.jobs,h.store.root⟩,h.effect.relocate rfl rfl rfl rfl⟩

end Accord.Run.Entry
