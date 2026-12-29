import SHITalgebra.Derived.Control.ScopeKeys

/-! 在同一张表上逐项初始化子帧。每个资源键已有一对父子名，
入口按资源身份归一。表中读者顺序不参与权限比较。 -/
namespace SHITalgebra.ForkBatch
open ScopeKeys (access init Fresh localOK)
open Owner (Name Env OwnOK)
open Owner.SharedRows (Rows WellFormed free source readers root add)
open ForkTree (Cut)
open Storage.Reactive (Rights)

abbrev State := Env × Rows

def slot (a : State) (z : Name) := a.1 (root a.2 z)
def mode (a : State) (z : Name) := access a.1 a.2 z

-- 观察一个名字时，它的所有者绑定、借用来源、写权限门和实际槽都要保留。
structure Same (a b : State) (z : Name) : Prop where
  binding : b.1 z = a.1 z
  origin : source b.2 z = source a.2 z
  gate : free b.2 z = free a.2 z
  target : slot b z = slot a z

variable {a b c : State} {x y z s : Nat} {k : Cut} {t : Table}

theorem Same.mode_eq (h : Same a b z) : mode b z = mode a z := by
  unfold mode access
  rw [h.gate, show b.1 (root b.2 z) = a.1 (root a.2 z) from h.target]

theorem Same.fresh (h : Same a b z) (ready : Fresh a.1 a.2 z) : Fresh b.1 b.2 z :=
  ⟨h.binding.trans ready.1, h.gate.trans ready.2⟩

theorem Same.trans (ab : Same a b z) (bc : Same b c z) : Same a c z :=
  ⟨bc.binding.trans ab.binding, bc.origin.trans ab.origin,
    bc.gate.trans ab.gate, bc.target.trans ab.target⟩

-- 一个可自由移交的名字没有活读者，故其他名字的读取不会跟着它移动。
private theorem apart {rs : Rows} (wf : WellFormed rs) (available : free rs x = true)
    (ne : z ≠ x) : root rs z ≠ x := by
  intro eq
  cases h : source rs z with
  | none => simp [root, h, ne] at eq
  | some r =>
    simp [root, h] at eq
    subst r
    have mem := (wf.inverse x z).mpr h
    simp [free, Owner.SharedRows.row] at available
    simp [available.2] at mem

private theorem other_shared {rs : Rows} (wf : WellFormed rs) (fy : source rs y = none)
    (zx : z ≠ x) (zy : z ≠ y) :
    free (add rs (root rs x) y) z = free rs z := by
  simp only [free, Owner.SharedRows.row, Owner.SharedRows.source_add fy,
    Owner.SharedRows.readers_add, zy, ↓reduceIte]
  by_cases hit : root rs x = z
  · have busy : free rs z = false := by
      cases h : free rs z
      · rfl
      · exact absurd hit (apart wf h (Ne.symm zx))
    simpa [free, Owner.SharedRows.row, hit] using busy.symm
  · simp [hit]

-- 用单步合同同时记录所选槽和其余名字。再借出时，根行会增加读者，
-- 但根原本就已共享，它的可用权限不变。
private theorem effect (wf : WellFormed a.2) (fresh : Fresh a.1 a.2 y) (ne : x ≠ y)
    (pass : init k s a.1 a.2 x y = some b) :
    (∀ z, z ≠ x → z ≠ y → Same a b z) ∧
    source b.2 x = source a.2 x ∧ (s ∉ k.shared → free b.2 x = free a.2 x) ∧
    slot b x = (if s ∈ k.moved then none else slot a x) ∧
    slot b y = (if s ∈ k.moved ∨ s ∈ k.shared then slot a x else none) := by
  obtain ⟨e,rs⟩ := a
  obtain ⟨f,ls⟩ := b
  change WellFormed rs at wf
  change Fresh e rs y at fresh
  change init k s e rs x y = some (f,ls) at pass
  have fy : source rs y = none := by
    have h := fresh.2
    simp [free] at h
    exact h.1
  by_cases m : s ∈ k.moved
  · by_cases sh : s ∈ k.shared
    · simp [init,m,sh,guard,failure] at pass
    by_cases fx : free rs x = true
    · have plain : source rs x = none := by simp [free] at fx; exact fx.1
      cases src : e x <;>
        simp [init,m,sh,guard,Owner.SharedRows.rewrite,Owner.touched,fx,fresh.2,
          Owner.resolve,src,fresh.1] at pass
      obtain ⟨rfl,rfl⟩ := pass
      refine ⟨?_,rfl,fun _ => rfl,by simp [slot,root,plain,m,Owner.transfer,Owner.swap,fresh.1],
        by simp [slot,root,fy,plain,m,Owner.transfer,Owner.swap,Ne.symm ne]⟩
      intro w wx wy
      refine ⟨by simp [Owner.transfer,Owner.swap,wx,wy],rfl,rfl,?_⟩
      simp [slot,Owner.transfer,Owner.swap,apart wf fx wx,apart wf fresh.2 wy]
    · simp [init,m,sh,guard,Owner.SharedRows.rewrite,Owner.touched,fx] at pass
  · by_cases sh : s ∈ k.shared
    · cases src : e (root rs x) <;> simp [init,m,sh,guard,src,fresh.1,fy] at pass
      obtain ⟨rfl,rfl⟩ := pass
      refine ⟨?_,by simp [Owner.SharedRows.source_add fy,ne],by simp [sh],
        by simp [slot,root,Owner.SharedRows.source_add fy,ne,m],
        by simp [slot,root,Owner.SharedRows.source_add fy,sh]⟩
      intro w wx wy
      exact ⟨rfl,by simp [Owner.SharedRows.source_add fy,wy],other_shared wf fy wx wy,
        by simp [slot,root,Owner.SharedRows.source_add fy,wy]⟩
    · simp [init,m,sh] at pass
      obtain ⟨rfl,rfl⟩ := pass
      exact ⟨fun _ _ _ => ⟨rfl,rfl,rfl,rfl⟩,rfl,fun _ => rfl,
        by simp [m],by simp [slot,root,fy,fresh.1,m,sh]⟩

structure Layout where
  src : Nat → Name
  dst : Nat → Name

def Layout.names (d : Layout) : List Nat → List Name
  | [] => []
  | i :: is => d.src i :: d.dst i :: d.names is

variable {d : Layout} {ids : List Nat} {p : Rights}

private theorem present (d : Layout) (mem : s ∈ ids) :
    d.src s ∈ d.names ids ∧ d.dst s ∈ d.names ids := by
  induction ids with
  | nil => contradiction
  | cons i is ih =>
    simp only [List.mem_cons] at mem
    rcases mem with eq | h
    · simp [Layout.names,eq]
    · simp [Layout.names, (ih h).1, (ih h).2]

def run (d : Layout) (k : Cut) : List Nat → State → Option State
  | [], st => some st
  | i :: is, st => do
    let next ← init k i st.1 st.2 (d.src i) (d.dst i)
    run d k is next

def Entry (d : Layout) (ids : List Nat) (p : Rights) (a : State) :=
  ∀ i ∈ ids, mode a (d.src i) = p i ∧ Fresh a.1 a.2 (d.dst i)

structure Result (d : Layout) (ids : List Nat) (k : Cut) (p : Rights)
    (t : Table) (a b : State) : Prop where
  owns : OwnOK b.1 t
  wf : WellFormed b.2
  rest : ∀ z, z ∉ d.names ids → Same a b z
  frame : ∀ i ∈ ids, source b.2 (d.src i) = source a.2 (d.src i) ∧
    (i ∉ k.shared → free b.2 (d.src i) = free a.2 (d.src i))
  fields : ∀ i ∈ ids,
    mode b (d.src i) = k.parent p i ∧ mode b (d.dst i) = k.child p i ∧
    slot b (d.src i) = (if i ∈ k.moved then none else slot a (d.src i)) ∧
    slot b (d.dst i) = (if i ∈ k.moved ∨ i ∈ k.shared then slot a (d.src i) else none)

-- 每一步都读取前一步的结果。把尚未处理的入口条件向后传，
-- 再用尾部对外部名字的保持性，证明已经处理的结果不会被覆盖。
theorem batch (own : OwnOK a.1 t) (wf : WellFormed a.2)
    (unique : (d.names ids).Nodup) (entry : Entry d ids p a) :
    ((run d k ids a).isSome = true ↔ ∀ i ∈ ids, localOK k p i) ∧
    ∀ out, run d k ids a = some out → Result d ids k p t a out := by
  induction ids generalizing a with
  | nil =>
    refine ⟨by simp [run], ?_⟩
    intro out pass
    cases pass
    exact ⟨own,wf,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩,by simp,by simp⟩
  | cons i is ih =>
    simp only [Layout.names, List.nodup_cons, List.mem_cons, not_or] at unique
    obtain ⟨⟨ne,src⟩,dst,tail⟩ := unique
    obtain ⟨before,fresh⟩ := entry i (by simp)
    have test := ScopeKeys.init_iff (k := k) before fresh
    cases step : init k i a.1 a.2 (d.src i) (d.dst i) with
    | none =>
      rw [step] at test
      have bad : ¬ localOK k p i := by simpa using test
      simp [run, step, bad]
    | some mid =>
      have good := test.mp (by rw [step]; rfl)
      have perm := ScopeKeys.rights before fresh ne step
      obtain ⟨valid,formed⟩ := ScopeKeys.preserves own wf step
      obtain ⟨other,origin,gate,left,right⟩ := effect wf fresh ne step
      have kept (z : Name) (hz : z ∈ d.names is) : Same a mid z :=
        other z (by grind) (by grind)
      have next : Entry d is p mid := by
        intro j hj
        obtain ⟨xs,ys⟩ := present d hj
        obtain ⟨accessed,clear⟩ := entry j (List.mem_cons_of_mem _ hj)
        exact ⟨(kept _ xs).mode_eq.trans accessed,(kept _ ys).fresh clear⟩
      obtain ⟨accept,post⟩ := ih valid formed tail next
      refine ⟨by simp [run,step,accept,good],?_⟩
      intro out pass
      have done := post out (by simpa [run,step] using pass)
      refine ⟨done.owns,done.wf,?_,?_,?_⟩
      · intro z miss
        simp only [Layout.names,List.mem_cons,not_or] at miss
        exact (other z miss.1 miss.2.1).trans (done.rest z miss.2.2)
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | mem
        · have l := done.rest _ src
          exact ⟨l.origin.trans origin,fun h => l.gate.trans (gate h)⟩
        · have l := kept _ (present d mem).1
          have r := done.frame j mem
          exact ⟨r.1.trans l.origin,fun h => (r.2 h).trans l.gate⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | mem
        · have l := done.rest _ src
          have r := done.rest _ dst
          exact ⟨l.mode_eq.trans perm.1,r.mode_eq.trans perm.2,
            l.target.trans left,r.target.trans right⟩
        · have field := done.fields j mem
          rwa [(kept _ (present d mem).1).target] at field

-- 所有要移动或共享的键都必须在清单内。未列出的键默认留在父侧。
def Ready (d : Layout) (ids : List Nat) (k : Cut) (a : State) : Prop :=
  (d.names ids).Nodup ∧ (∀ i ∈ k.moved ++ k.shared, i ∈ ids) ∧
  ∀ i ∈ ids, Fresh a.1 a.2 (d.dst i)

-- 父名即使是别名，它的根也不在子帧的清理清单中。
theorem Ready.outside (ready : Ready d ids k a) (wf : WellFormed a.2)
    (mem : s ∈ ids) : root a.2 (d.src s) ∉ ids.map d.dst := by
  have sep {xs : List Nat} (nd : (d.names xs).Nodup) (i j : Nat)
      (hi : i ∈ xs) (hj : j ∈ xs) : d.src i ≠ d.dst j := by
    induction xs with
    | nil => contradiction
    | cons x rest ih =>
      simp only [Layout.names,List.nodup_cons,List.mem_cons,not_or] at nd
      rcases List.mem_cons.mp hi with rfl | m <;> rcases List.mem_cons.mp hj with rfl | n
      · exact nd.1.1
      · exact fun e => nd.1.2 (e.symm ▸ (present d n).2)
      · exact fun e => nd.2.1 (e ▸ (present d m).1)
      · exact ih nd.2.2 m n
  intro h
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
  exact apart wf (ready.2.2 j hj).2 (sep ready.1 s j mem hj) eq.symm

instance (d : Layout) (ids : List Nat) (k : Cut) (a : State) : Decidable (Ready d ids k a) := by
  unfold Ready Fresh
  infer_instance

def check (d : Layout) (ids : List Nat) (k : Cut) (a : State) : Option State :=
  if Ready d ids k a then run d k ids a else none

def input (d : Layout) (a : State) : Rights := fun i => mode a (d.src i)

private theorem Ready.entry (h : Ready d ids k a) : Entry d ids (input d a) a :=
  fun i mem => ⟨rfl,h.2.2 i mem⟩

theorem check_iff (own : OwnOK a.1 t) (wf : WellFormed a.2) :
    (check d ids k a).isSome = true ↔ Ready d ids k a ∧ k.ok (input d a) = true := by
  unfold check
  split
  · rename_i ready
    rw [(batch own wf ready.1 ready.entry).1, and_iff_right ready]
    have cover := ready.2.1
    simp only [List.mem_append,Cut.ok,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,
      Bool.not_eq_true',localOK] at cover ⊢
    grind
  · simp_all

theorem checked (own : OwnOK a.1 t) (wf : WellFormed a.2)
    (pass : check d ids k a = some b) :
    Result d ids k (input d a) t a b ∧
    Storage.Reactive.compatible (k.parent (input d a)) (k.child (input d a)) := by
  obtain ⟨ready,ok⟩ := (check_iff (d := d) (ids := ids) (k := k) own wf).mp
    (by rw [pass]; rfl)
  rw [check, ite_eq_left ready] at pass
  exact ⟨(batch own wf ready.1 ready.entry).2 _ pass, (ForkTree.split ok).2.2⟩

private theorem names_perm {js : List Nat} (d : Layout) (perm : ids.Perm js) :
    (d.names ids).Perm (d.names js) := by
  induction perm with
  | nil => exact .nil
  | cons i _ ih => exact .cons _ (.cons _ ih)
  | swap i j is =>
    exact List.Perm.append_right (d.names is)
      (List.perm_append_comm (l₁ := [d.src j,d.dst j]) (l₂ := [d.src i,d.dst i]))
  | trans _ _ ih jh => exact ih.trans jh

theorem order_iff {js : List Nat} (perm : ids.Perm js)
    (own : OwnOK a.1 t) (wf : WellFormed a.2) :
    (check d ids k a).isSome = (check d js k a).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff own wf, check_iff own wf]
  simp only [Ready, (names_perm d perm).nodup_iff, perm.mem_iff]

private theorem listed (d : Layout) (z : Name) (mem : z ∈ d.names ids) :
    ∃ i ∈ ids, z = d.src i ∨ z = d.dst i := by
  induction ids with
  | nil => contradiction
  | cons i is ih =>
    rcases List.mem_cons.mp mem with eq | rest
    · exact ⟨i,by simp,.inl eq⟩
    rcases List.mem_cons.mp rest with eq | tail
    · exact ⟨i,by simp,.inr eq⟩
    obtain ⟨j,hj,h⟩ := ih tail
    exact ⟨j,List.mem_cons_of_mem _ hj,h⟩

-- 名字表的观察结果与清单次序无关。不要求读者列表的物理顺序相同。
theorem order_same {js : List Nat} (perm : ids.Perm js)
    (own : OwnOK a.1 t) (wf : WellFormed a.2)
    (first : check d ids k a = some b) (second : check d js k a = some c) (z : Name) :
    mode b z = mode c z ∧ slot b z = slot c z := by
  have one := (checked own wf first).1
  have two := (checked own wf second).1
  by_cases hit : z ∈ d.names ids
  · obtain ⟨i,hi,eq⟩ := listed d z hit
    obtain ⟨l,r,u,v⟩ := one.fields i hi
    obtain ⟨l',r',u',v'⟩ := two.fields i (perm.mem_iff.mp hi)
    rcases eq with rfl | rfl
    · exact ⟨l.trans l'.symm,u.trans u'.symm⟩
    · exact ⟨r.trans r'.symm,v.trans v'.symm⟩
  · have h := one.rest z hit
    have g := two.rest z (mt (names_perm d perm).mem_iff.mpr hit)
    exact ⟨h.mode_eq.trans g.mode_eq.symm,h.target.trans g.target.symm⟩

end SHITalgebra.ForkBatch
