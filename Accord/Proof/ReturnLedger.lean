import Accord.Proof.ReturnSlots

/-! 直接调用核账失败时，指出实际出错的槽或一对冲突的名字。 -/
namespace Accord.Run.Entry
open Return

variable {a b out : Frame} {ports handed seen : List Nat} {err : String} {i j : Nat}

def Visible (b : Frame) (ports : List Nat) :=
  ∀ ⦃i⦄, (b.env i).isSome → i ∈ ports

/-- width 以内的反例。只有移交的槽和新建的槽需要按唯一性核对。 -/
inductive Dispute (a b out : Frame) (handed : List Nat) : String → Prop
  | changed (s : Nat) (lt : s < max out.width b.width)
      (live : (a.heap.data s).isSome) (kept : s ∉ handed)
      (changed : a.heap.data s ≠ b.heap.data s ∨ s ∈ b.released) :
      Dispute a b out handed "RESOURCE: 调用改动了未移交的对象"
  | stale (i s : Nat) (lt : i < max out.width b.width)
      (link : out.env i = some s) (absent : b.heap.data s = none) :
      Dispute a b out handed "RESOURCE: 归还了失效对象"
  | duplicate (j i s : Nat) (before : j < i) (lt : i < max out.width b.width)
      (left : out.env j = some s) (right : out.env i = some s)
      (live : (b.heap.data s).isSome) (must : MustReturn a handed s) :
      Dispute a b out handed "ALIAS: 重复归还同一对象"
  | orphan (s : Nat) (lt : s < max out.width b.width)
      (live : (b.heap.data s).isSome) (must : MustReturn a handed s)
      (miss : ∀ i, i < max out.width b.width → out.env i ≠ some s) :
      Dispute a b out handed "LEAK: 调用结果未接管"

private def Seen (a out : Frame) (handed seen : List Nat) (i : Nat) :=
  ∀ s, s ∈ seen ↔ MustReturn a handed s ∧ ∃ j, j < i ∧ out.env j = some s

private theorem name_error (all : Visible b ports)
    (h : Seen a out handed seen i) (lt : i < max out.width b.width)
    (fail : returnName a b out ports handed i seen = .error err) :
    Dispute a b out handed err := by
  unfold returnName at fail
  split at fail
  · rename_i leak
    simp at leak
    exact False.elim (leak.2 (all leak.1))
  split at fail
  · rename_i bad
    cases fail
    simp at bad
    exact .changed i lt bad.1.1 bad.1.2 bad.2
  split at fail
  · contradiction
  rename_i s link
  split at fail
  · rename_i dead
    cases fail
    exact .stale i s lt link (by simpa using dead)
  rename_i live
  split at fail
  · split at fail
    · rename_i dup
      cases fail
      obtain ⟨need,j,prev,alias⟩ := (h s).mp (List.contains_iff_mem.mp dup)
      exact .duplicate _ _ _ prev lt alias link (by simpa [Option.isSome_iff_ne_none] using live) need
    contradiction
  contradiction

private theorem names {n}
    (all : Visible b ports)
    (h : Seen a out handed seen i) (len : i+n = max out.width b.width) :
    let scan := forIn (List.range' i n) seen fun k acc => do
      let next ← returnName a b out ports handed k acc
      pure (ForInStep.yield next)
    match scan with
    | .ok last => Seen a out handed last (max out.width b.width)
    | .error e => Dispute a b out handed e := by
  induction n generalizing i seen with
  | zero =>
    rw [Nat.add_zero] at len
    subst i
    exact h
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons]
    cases step : returnName a b out ports handed i seen with
    | error err =>
      exact name_error all h (by omega) step
    | ok next =>
      apply ih (i := i+1) (seen := next) _ (by omega)
      intro s
      rw [(returnName_ok step).2.1,h s]
      simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right,exists_or,exists_eq_left]
      grind
private theorem orphan {xs : List Nat}
    (h : Seen a out handed seen (max out.width b.width))
    (bound : ∀ i ∈ xs, i < max out.width b.width)
    (fail : (forIn (m := Check) xs PUnit.unit fun s _ =>
      if unclaimed a b handed seen s then do
        throw "LEAK: 调用结果未接管"
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit)) = .error err) :
    Dispute a b out handed err := by
  induction xs with
  | nil => contradiction
  | cons s xs ih =>
    rw [List.forIn_cons] at fail
    split at fail
    · rename_i bad
      cases fail
      simp [unclaimed] at bad
      have must : MustReturn a handed s := bad.1.2.symm
      exact .orphan s (bound _ (.head _)) bad.1.1 must fun i lt eq =>
        bad.2 ((h s).mpr ⟨must,i,lt,eq⟩)
    exact ih (fun i m => bound i (.tail _ m)) fail

theorem dispute (all : Visible b ports)
    (fail : resume a b out ports handed = .error err) :
    Dispute a b out handed err := by
  simp only [resume,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] at fail
  have h := names (a := a) (handed := handed) (out := out) (seen := []) (i := 0)
    (n := max out.width b.width) all (by simp [Seen]) (by simp)
  dsimp only at h
  split at h
  · rename_i ys scan
    rw [scan] at fail
    simp only [Except.bind,Bind.bind,← List.range_eq_range'] at fail
    split at fail
    · rename_i err2 errAt
      cases fail
      exact orphan h (fun _ => List.mem_range.mp) errAt
    contradiction
  rename_i e scan
  rw [scan] at fail
  cases fail
  exact h
/-- 正反两个方向都落实到解释器的 resume。用 Within 保证活槽都在扫描范围内。 -/
theorem resume_iff (inside : Within b) :
    (∃ f, resume a b out ports handed = .ok f) ↔
      Balanced a b out ports handed (max out.width b.width) := by
  refine ⟨fun ⟨_,ok⟩ => resume_balanced ok,fun good => ?_⟩
  cases ran : resume a b out ports handed with
  | ok f => exact ⟨f,rfl⟩
  | error e =>
    exfalso
    have all : Visible b ports := by
      intro i live
      by_cases lt : i < b.width
      · exact (good.names i (Nat.lt_of_lt_of_le lt (Nat.le_max_right _ _))).port live
      rw [inside.names i (Nat.le_of_not_lt lt)] at live
      contradiction
    cases dispute all ran with
    | changed s lt live kept bad =>
      obtain ⟨same,stable⟩ := (good.names s lt).kept live kept
      exact bad.elim (· same) stable
    | stale i s lt link dead =>
      have live := (good.names i lt).live s link
      rw [dead] at live
      contradiction
    | duplicate j i s before lt left right live must =>
      have bound : s < b.width := by
        apply Nat.lt_of_not_le
        intro le
        rw [inside.data s le] at live
        contradiction
      obtain ⟨k,_,_,unique⟩ := good.returned s (by omega) live must
      have eji := (unique j (by omega) left).symm.trans (unique i lt right)
      omega
    | orphan s lt live must miss =>
      obtain ⟨i,hi,found,_⟩ := good.returned s lt live must
      exact miss i hi found

end Accord.Run.Entry
