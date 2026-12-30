import Accord.Proof.FrameMemory
import Accord.Proof.Handoff

/-! 复合对象逐列装入、逐列接回。类型中仅拥有资源的列贡献一个名字。 -/
namespace Accord.NameBalance
open Run Physical SHITalgebra

def columns (xs : List (Nat × Ty)) : List Nat := (xs.filter (·.2.resource)).map Prod.fst

def born (x : Nat) := Owner.Instr.create x 0 0

theorem Steps.ofHints {f g : Frame} {op : Op} {xs}
    (eq : op.effects.map Projection.Replay.eraseHint = xs)
    (ran : Steps f g xs) : Steps f g op.effects := by
  intro i
  rw [← erase_net,eq,ran]

private theorem fold {α} {fields : List (Nat × Ty)}
    {step : Nat × Ty → Frame × α → Check (ForInStep (Frame × α))}
    {a b : Frame × α} (act : Nat → Owner.Instr) (size : α → Nat → Prop)
    (fit : size a.2 fields.length) (ok : forIn fields a step = .ok b)
    (next : ∀ x ty p t n, size p.2 (n+1) → step (x,ty) p = .ok t →
      ∃ q, t = .yield q ∧ size q.2 n ∧ Steps p.1 q.1 (if ty.resource then [act x] else [])) :
    Steps a.1 b.1 ((columns fields).map act) := by
  induction fields generalizing a with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    exact .same rfl rfl
  | cons x fields ih =>
    obtain ⟨x,ty⟩ := x
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := bind_ok ok
    obtain ⟨q,rfl,len,start⟩ := next x ty a t fields.length fit one
    have last := ih len rest
    have all := start.append last
    cases h : ty.resource <;> simpa [columns,h] using all

variable {f g : Frame} {root : Nat} {fields : List (Nat × Ty)}

theorem packed (ok : sealCell f root fields = .ok g) :
    Steps f g ((columns fields).map Owner.Instr.free) := by
  unfold sealCell at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  split at rest
  · contradiction
  obtain ⟨⟨b,parts⟩,loop,eq⟩ := bind_ok rest
  cases eq
  refine fold .free (fun _ _ => True) trivial loop ?_
  rintro x ty ⟨u,parts⟩ t n _ hit
  dsimp only at hit
  split at hit
  · rename_i plain
    simp at plain
    split at hit
    · cases hit; simp only [plain,Bool.false_eq_true,↓reduceIte]
      exact ⟨_,rfl,trivial,.same rfl rfl⟩
    · contradiction
  rename_i own
  simp at own
  simp only [own,ite_true]
  split at hit
  · rename_i mem
    cases hit
    refine ⟨_,rfl,trivial,Delta.single ?_⟩
    apply NameBalance.vacant_free <;> first | rfl | simpa using mem
  obtain ⟨⟨_,v⟩,one,k⟩ := bind_ok hit
  cases k
  unfold sealField at one
  obtain ⟨j,slot,tail⟩ := bind_ok one
  repeat' first | contradiction | split at tail
  cases tail
  refine ⟨_,rfl,trivial,Delta.single ?_⟩
  apply withdrawn (s := j) <;> first | rfl | exact (live_ok slot).1

private theorem next_part (xs : Subarray Stored) {n : Nat} (len : xs.size = n+1) :
    ∃ v ys, Std.Stream.next? xs = some (v,ys) ∧ ys.size = n := by
  rw [Subarray.size_eq] at len
  have pos : xs.start < xs.stop := by omega
  simp only [Std.Stream.next?]
  split
  · refine ⟨_,_,rfl,?_⟩
    rw [Subarray.size_eq]
    change xs.stop - (xs.start + 1) = n
    omega
  · contradiction

theorem unpacked (ok : openCell f root fields = .ok g) :
    Steps f g ((columns fields).map born) := by
  unfold openCell at ok
  obtain ⟨s,_,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  rename_i parts valid len
  obtain ⟨⟨b,tail⟩,loop,eq⟩ := bind_ok rest
  cases eq
  refine fold born (fun (xs : Subarray Stored) n => xs.size = n) ?_ loop ?_
  · show (Std.toStream parts : Subarray Stored).size = fields.length
    simp [Std.toStream,Subarray.size_eq,beq_iff_eq.mp len]
  rintro x ty ⟨u,xs⟩ t n size hit
  obtain ⟨val,ys,front,num⟩ := next_part xs size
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
    simp only [mode,Bool.false_eq_true,↓reduceIte]
    refine ⟨_,rfl,num,?_⟩
    first
    | exact .same rfl rfl
    | (apply Delta.single; apply vacant_new <;> rfl)
    | (apply Delta.single; apply allocated (s := freeSlot u) <;> first | rfl | exact free.1)

end Accord.NameBalance
