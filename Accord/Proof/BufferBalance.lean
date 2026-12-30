import Accord.Proof.ElementAccess
import Accord.Proof.FieldBalance

/-! 同一槽可有多个只读名字。这部分只计算名字和占位的增减，不要求名字到槽的单射。 -/
namespace Accord.NameBalance
open Run BufferProof SHITalgebra

variable {f g : Frame} {block id : Nat} {ty : Ty}

theorem into_block (into : InBlock f g block id ty) (i : Nat) :
    count g i = count f i - (if ty.resource then unit i id else 0) := by
  obtain ⟨_,_,_,_,_,_,p⟩ := into
  cases p with
  | scalar _ plain _ same keep => simp [count,plain,same,keep.1]
  | vacant own mem gone keep =>
    simp only [count,keep.1,← gone,vacant_drop mem,own,ite_true]
    omega
  | object s _ own _ same _ name _ gone _ _ names =>
    have env : g.env = put f.env id none := by
      funext j
      by_cases eq : j = id
      · simp [put,eq,gone]
      · simp [put,eq,names j eq]
    simp only [count,env,remove_mark name,same,own,ite_true]
    omega

theorem elements {op l root} (h : Tracked root f) (ok : Run.elements f op l = .ok g) :
    Steps f g (Op.elements op l).effects := by
  have eff := effect h ok
  cases op with
  | append b x ty =>
    intro i
    have eq := into_block (ty := ty) (block := b) (id := x) eff i
    cases own : ty.resource <;> simp [Op.effects,net,change,own] at eq ⊢ <;> omega
  | take b x ty s =>
    intro i
    have eq := into_block (ty := ty) (block := b) (id := x) eff i
    cases own : ty.resource <;> simp [Op.effects,net,change,own] at eq ⊢ <;> omega
  | relocate =>
    obtain ⟨_,_,_,_,_,_,_,_,_,env,vac,_⟩ := eff
    exact .same env.symm vac.symm
  | get =>
    obtain ⟨_,_,_,_,_,_,_,_,env,vac,_⟩ := eff
    exact .same env.symm vac.symm
  | set =>
    obtain ⟨_,_,_,_,_,_,_,_,_,held,same,_⟩ := eff
    exact .same held.1.symm same.symm
  | swapLast =>
    obtain ⟨_,_,_,held,same,_⟩ := eff
    exact .same held.1.symm same.symm

/-- 端口只交接 E 的名字责任。物理帧由 enter 和 leave 初始化及接回。 -/
def resident : Op → List Owner.Instr
  | .port _ => []
  | op => op.effects

def Local (f g : Frame) (op : Op) := op.exactHandoff → Steps f g (resident op)

end Accord.NameBalance
