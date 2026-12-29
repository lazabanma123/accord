import SHITalgebra.Derived.L1.L1Metadata

/-! 对没有物理布局的整槽，E 的每一步都能在获准的实例表上同步执行。 -/
namespace SHITalgebra.L1.Metadata.Static
open Owner
open E.Capability (Key)

def allowed (host : List Key) (o : Option Info) : Bool :=
  o.any fun i => i.layout.isNone && i.release.all (host.contains ·)

def covered (host : List Key) (p : Policy) : Action → Bool
  | .op (.create x s _) => allowed host (p.lookup x s)
  | .element box base x s _ => allowed host (p.elementInfo box base x s)
  | .op _ | .skip => true
  | .request k => host.contains k
  | .window .. => false

structure Fits (host : List Key) (e : Env) (w : World) : Prop where
  rows : ∀ r ∈ w, e r.owner = some r.slot ∧ r.info.release.all (host.contains ·)
  names : ∀ x s, e x = some s → ∃ r ∈ w, r.owner = x

variable {host : List Key} {w : World} {e : Env} {x y : Name} {s : Slot}
  {f g : E.State} {p : Policy}

theorem start (host : List Key) : Fits host Frame.start.env [] :=
  ⟨by simp,by intro x s h; contradiction⟩

theorem Fits.finished (ok : Fits host Frame.start.env w) : w = [] := by
  cases w with
  | nil => rfl
  | cons r rs => have h := (ok.rows r List.mem_cons_self).1; contradiction

private theorem Fits.absent (ok : Fits host e w) (h : e x = none) : find w x = none := by
  apply List.find?_eq_none.mpr
  intro r m eq
  have live := (ok.rows r m).1
  rw [eq_of_beq eq,h] at live
  contradiction

private theorem Fits.live (ok : Fits host e w) (h : e x = some s) :
    ∃ r, find w x = some r ∧ r.info.release.all (host.contains ·) := by
  cases hit : find w x with
  | none =>
    obtain ⟨r,m,eq⟩ := ok.names _ _ h
    exact False.elim (List.find?_eq_none.mp hit r m (by simp [eq]))
  | some r => exact ⟨_,rfl,(ok.rows r (List.mem_of_find?_eq_some hit)).2⟩

private theorem Fits.moved (ok : Fits host e w) (dst : e y = none) :
    Fits host (transfer e x y) (w.map (rename x y)) := by
  have renamed (r : Row) (m : r ∈ w) : (rename x y r).owner = swap x y r.owner := by
    have ne : r.owner ≠ y := by
      intro eq
      have live := (ok.rows r m).1
      rw [eq,dst] at live; contradiction
    by_cases h : r.owner = x <;> simp [rename,swap,h,ne]
  constructor
  · intro q m
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
    rw [transfer,renamed r mem,swap_twice]
    have pass := ok.rows r mem
    unfold rename; split <;> exact pass
  · intro z u h
    obtain ⟨r,m,eq⟩ := ok.names _ _ h
    exact ⟨_,List.mem_map.mpr ⟨r,m,rfl⟩,by rw [renamed r m,eq,swap_twice]⟩

private theorem Fits.freed (ok : Fits host e w) (x : Name) :
    Fits host (put e x none) (w.filter fun r => r.owner != x) := by
  constructor
  · intro r m
    obtain ⟨mem,ne⟩ := List.mem_filter.mp m
    simp at ne
    simpa [put,ne] using ok.rows r mem
  · intro z u h
    unfold put at h
    split at h
    · contradiction
    rename_i ne
    obtain ⟨r,m,eq⟩ := ok.names _ _ h
    exact ⟨r,List.mem_filter.mpr ⟨m,by simp [eq,ne]⟩,eq⟩

private theorem register_ok {o : Option Info} (ok : Fits host f.env w)
    (grant : allowed host o) (name : f.env x = none) (slot : f.table.live s = false) :
    ∃ v, register w x s o = some (v,none) ∧ Fits host (put f.env x (some s)) v := by
  obtain ⟨i,rfl,gate⟩ := (Option.any_eq_true ..).mp grant
  obtain ⟨layout,auth⟩ := Bool.and_eq_true_iff.mp gate
  have free : w.any (fun r => r.slot == s) = false := by
    apply List.any_eq_false.mpr
    intro r m eq
    have hit := (ok.rows r m).1
    rw [eq_of_beq eq] at hit
    rw [(f.owns.cover _).mpr ⟨_,hit⟩] at slot; contradiction
  have l := Option.isNone_iff_eq_none.mp layout
  refine ⟨⟨x,s,i,none⟩ :: w,by simp [register,ok.absent name,free,l,guard],?_,?_⟩
  · intro r m
    rcases List.mem_cons.mp m with rfl | mem
    · exact ⟨by simp [put],auth⟩
    have ne : r.owner ≠ x := by
      intro h
      have live := (ok.rows r mem).1
      rw [h,name] at live; contradiction
    simpa [put,ne] using ok.rows r mem
  · intro z u h
    unfold put at h
    split at h
    · subst z; exact ⟨_,List.mem_cons_self,rfl⟩
    obtain ⟨r,m,eq⟩ := ok.names _ _ h
    exact ⟨r,List.mem_cons_of_mem _ m,eq⟩

theorem create_step {n : Nat} (h : f.advance [.create x s n] = some g) :
    f.env x = none ∧ f.table.live s = false ∧ g.env = put f.env x (some s) := by
  rw [Frame.advance_iff] at h
  cases hx : f.env x <;> cases hs : f.table.live s <;>
    simp [evalWith,Owner.lower,Owner.resolve,hx,SHITalgebra.execute,Table.step,hs] at h
  exact ⟨rfl,rfl,h.1.symm⟩

theorem sync {i : Instr} (ok : Fits host f.env w) (grant : covered host p (.op i))
    (h : f.advance [i] = some g) :
    ∃ v k, step p w i = some (v,k) ∧ Fits host g.env v ∧ k.all (host.contains ·) := by
  cases i with
  | create x s n =>
    obtain ⟨name,slot,eq⟩ := create_step h
    obtain ⟨v,hit,after⟩ := register_ok ok (o := p.lookup x s) grant name slot
    exact ⟨v,none,hit,eq.symm ▸ after,rfl⟩
  | move x y =>
    rw [Frame.advance_iff] at h
    cases hx : f.env x <;> cases hy : f.env y <;>
      simp [evalWith,Owner.lower,Owner.resolve,hx,hy,SHITalgebra.execute] at h
    obtain ⟨r,hit,_⟩ := ok.live hx
    rw [← h.1]
    exact ⟨_,none,by simp [step,hit,ok.absent hy,guard],ok.moved hy,rfl⟩
  | read x | write x _ | free x =>
    rw [Frame.advance_iff] at h
    cases hx : f.env x <;> simp [evalWith,Owner.lower,Owner.resolve,hx] at h
    all_goals
      obtain ⟨r,hit,auth⟩ := ok.live hx
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
      have same := (Prod.mk.inj (Option.some.inj eq)).1
      rw [← same]
      first
      | exact ⟨_,r.info.release,free_iff.mpr ⟨r,hit,rfl,rfl⟩,ok.freed _,auth⟩
      | exact ⟨w,none,by simp [step,guard,hit],ok,rfl⟩

theorem sync_element {box : Name} {base n : Nat} (ok : Fits host f.env w)
    (grant : covered host p (.element box base x s n))
    (h : f.advance [.create x s n] = some g) :
    ∃ v, (Action.element box base x s n).run p w = some (v,none) ∧ Fits host g.env v := by
  obtain ⟨name,slot,eq⟩ := create_step h
  rw [eq]
  exact register_ok ok (o := p.elementInfo box base x s) grant name slot

end SHITalgebra.L1.Metadata.Static
