import Accord.IR.ExitPorts
import Accord.Proof.PortScan

/-! 端口摘要只看重数。相同的摘要可以互换，每条实际完成的路径
    都能从其入口摘要走到一个通过出口核对的摘要。 -/
namespace Accord.ExitPorts
open NameBalance

variable {out : List Nat} {s a b c : State} {i : Nat} {xs ys : List Op}

def credit (s : State) (i : Nat) : Int := (s.plus.count i : Int) - s.minus.count i

structure Same (a b : State) : Prop where
  credit : ∀ i, ExitPorts.credit a i = ExitPorts.credit b i
  fields : a.fields.Perm b.fields

theorem same (ok : equal a b) : Same a b := by
  simp only [equal,Bool.and_eq_true,List.isPerm_iff] at ok
  refine ⟨?_,ok.2⟩
  intro j
  have eq := ok.1.count_eq j
  simp only [List.count_append] at eq
  unfold credit
  omega

theorem Same.refl (s : State) : Same s s := ⟨fun _ => rfl,.refl _⟩
theorem Same.symm (h : Same a b) : Same b a :=
  ⟨fun j => (h.credit j).symm,h.fields.symm⟩
theorem Same.trans (h : Same a b) (g : Same b c) : Same a c :=
  ⟨fun j => (h.credit j).trans (g.credit j),h.fields.trans g.fields⟩

structure Closed (out : List Nat) (s : State) : Prop where
  counts : ∀ i, credit s i = ((out ++ s.fields).count i : Int)
  distinct : (out ++ s.fields).Nodup

theorem closed (ok : complete out s) : Closed out s := by
  simp only [complete,Bool.and_eq_true,List.isPerm_iff,decide_eq_true_eq] at ok
  refine ⟨?_,ok.2⟩
  intro j
  unfold credit
  rw [ok.1.count_eq j, List.count_append]
  omega

theorem Closed.cast (ok : Closed out a) (eq : Same a b) : Closed out b :=
  ⟨fun j => by rw [←eq.credit,ok.counts,(eq.fields.append_left out).count_eq],
    (eq.fields.append_left out).nodup_iff.mp ok.distinct⟩

theorem advance_credit (s : State) (op : Op) (i : Nat) :
    credit (advance s op) i = credit s i - net i (ports op) := by
  cases op <;> try exact (Int.sub_zero _).symm
  case port port =>
    cases port <;> simp only [advance,credit,ports,net_one,change,NameBalance.unit,List.count_cons,
      beq_iff_eq]
    all_goals repeat' split
    all_goals omega

theorem block_credit (s : State) (xs : List Op) (i : Nat) :
    credit (xs.foldl advance s) i = credit s i - PortScan.bump i xs := by
  induction xs generalizing s with
  | nil => simp [PortScan.bump,net_nil]
  | cons op xs ih =>
    rw [List.foldl_cons,ih,advance_credit]
    simp only [PortScan.bump,List.flatMap_cons,net_append]
    omega

theorem Same.block (eq : Same a b) (xs : List Op) :
    Same (xs.foldl advance a) (xs.foldl advance b) := by
  induction xs generalizing a b with
  | nil => exact eq
  | cons op xs ih =>
    refine ih ⟨fun j => by rw [advance_credit,advance_credit,eq.credit],?_⟩
    cases op <;> try exact eq.fields
    case port op => cases op <;> exact eq.fields
    case gather => exact .refl _

end Accord.ExitPorts
