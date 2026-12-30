import Accord.Proof.ReturnBasis
import Accord.Proof.ReturnLedger

/-! 对已经交付的名字，不需要再假设核账成功。用物理权限保护未移交
    的槽，借助实际交接的唯一性排除失效绑定和重复接管。 -/
namespace Accord.Run.Entry.Transfer
open Access

variable {a b child f out : Frame} {args : ArgsList} {handed : List Nat}
    {err : String} {code : CheckedProcedures} {d n : Nat} {p : Procedure} {label : String}

def Intact (a b : Frame) (args : ArgsList) :=
  ∀ ⦃s⦄, (a.heap.data s).isSome → ¬Return.Handed a args s →
    a.heap.data s = b.heap.data s ∧ s ∉ b.released

def Accounted (a b : Frame) (args : ArgsList) :=
  ∀ ⦃s⦄, Due a args s → (b.heap.data s).isSome → ∃ x, b.env x = some s

/-- 假如出口的槽没有名字，反向追溯到入口。新槽不可能在入口就存活，
    原来交出的活实参也不可能在入口就没有名字。 -/
theorem accounted {cross : Bool}
    (entered : enter f args cross = .ok (a,child)) (yes : cross)
    (proof : Access.Verified code n d p (stamp child label))
    (ran : executeCode code.items d p.code (stamp child label) = .ok b)
    (actual : Available a args) : Accounted a b args := by
  obtain ⟨eq,mix⟩ := enter_mixed entered
  rw [eq] at actual ⊢
  intro s due live
  apply Classical.byContradiction
  intro no
  have hidden := (coverage proof ran).2.1 (s := s) ⟨live,fun i h => no ⟨i,h⟩⟩
  rcases due with ⟨m,x,mem,hp,_,atX⟩|absent
  · obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
    have ready : x ∉ f.vacant := by
      rcases NameBalance.count_one (actual mem hp) with real|missing
      · exact real.2
      exact absurd atX (by rw [missing.1]; simp)
    change f.env x = some s at atX
    have bind := mix.binding _ _ hit
    simp [Input.Bound,hp,ready,atX] at bind
    exact hidden.2 (i+1) bind.1
  have present : (child.heap.data s).isSome := hidden.1
  rw [mix.heap,ite_eq_left yes] at present
  rw [show f.heap.data s = none from absent] at present
  contradiction

theorem intact {cross : Bool} (modes : args.map Prod.fst = p.modes)
    (entered : enter f args cross = .ok (a,child)) (yes : cross)
    (proof : Access.Verified code n d p (stamp child label))
    (ran : executeCode code.items d p.code (stamp child label) = .ok b) :
    Preserved a b → Intact a b args := by
  intro service
  obtain ⟨eq,mix⟩ := enter_mixed entered
  rw [eq]
  intro s live old
  by_cases nz : s = 0
  · subst s; rw [eq] at service; exact ⟨service.data.symm,service.fresh⟩
  obtain ⟨shield,_⟩ := hidden (s := s) mix yes live old nz
  have stable := proof.entry.2.2 ran
  rw [←modes] at stable
  have cell := (stable.stable (s := s) ⟨shield.live,shield.readonly⟩).2
  have fromParent : child.heap = f.heap := by rw [mix.heap,ite_eq_left yes]
  refine ⟨?_,((coverage proof ran).1.kept s).mpr cell.epoch⟩
  exact (cell.data.trans (by rw [show (stamp child label).heap = f.heap from fromParent])).symm

theorem settle {ports : List Nat}
    (valid : Valid (args.map Prod.fst) b)
    (safe : Intact a b args) (complete : Accounted a b args)
    (places : Places a b args out [] [] [])
    (sent : ∀ s, s ∈ handed ↔ Return.Handed a args s)
    (all : Visible b ports) :
    ∃ g, resume a b out ports handed = .ok g := by
  cases ran : resume a b out ports handed
  case ok g => exact ⟨g,rfl⟩
  exfalso
  have witness := dispute all ran
  have claimed {s} (must : Return.MustReturn a handed s) : Due a args s :=
    must.imp_left (sent s).mp
  have empty (x : Nat) : ¬Held [] x := by simp [Held]
  cases witness with
  | changed s _ live kept bad =>
    obtain ⟨same,saved⟩ := safe live (mt (sent s).mpr kept)
    exact (bad.elim (· same) saved).elim
  | stale x s _ link absent =>
    have missing (i) (h : b.env i = some s) : False := by
      have yes := valid.live h
      rw [absent] at yes; contradiction
    by_cases due : Due a args s
    · obtain ⟨i,atI,_⟩ := (places.link due ⟨link,empty x⟩).2.2
      exact missing i atI
    obtain ⟨old,present⟩ := not_or.mp due
    have same := (safe (Option.isSome_iff_ne_none.mpr present) old).1
    exact present (same.trans absent)
  | duplicate j i s before _ left right _ must =>
    have same := places.unique (claimed must) ⟨left,empty j⟩ ⟨right,empty i⟩
    exact (Nat.ne_of_lt before same).elim
  | orphan s _ live must miss =>
    have due := claimed must
    obtain ⟨i,atI⟩ := complete due live
    obtain ⟨x,got⟩ := places.exact due atI (by simp)
    have lt := (places.link due got).1
    exact miss x (Nat.lt_of_lt_of_le lt (Nat.le_max_left _ _)) got.1

end Accord.Run.Entry.Transfer
