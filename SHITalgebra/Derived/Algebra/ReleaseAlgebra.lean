import SHITalgebra.Derived.Algebra.Nested
import SHITalgebra.Derived.Algebra.Identities

/-! 只观察释放顺序与必经释放。这里的等式不能用来删除实际执行步骤。 -/
namespace SHITalgebra.E.Dep.Flow.ReleaseOrder

structure Profile (α : Type) where
  G : Set (α × α)
  M : Set α

namespace Profile
variable {α : Type} (a b d : Profile α) (q : Set (α × α))

theorem ext {x y : Profile α} (g : ∀ e, e ∈ x.G ↔ e ∈ y.G)
    (m : ∀ c, c ∈ x.M ↔ c ∈ y.M) : x = y := by
  cases x
  cases y
  exact congrArg₂ Profile.mk (Set.ext g) (Set.ext m)

-- q 是出口可保留的依赖。入口边要么由本段释放子槽解除，要么继续传给出口。
def pre : Set (α × α) := {e | e ∈ a.G ∧ (e.1 ∈ a.M ∨ e ∈ q)}

instance : SemilatticeInf (Profile α) where
  le x y := x.G ⊆ y.G ∧ x.M ⊆ y.M
  le_refl x := ⟨Set.Subset.rfl,Set.Subset.rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,h.2.trans k.2⟩
  le_antisymm _ _ h k := ext (fun _ => ⟨@h.1 _,@k.1 _⟩) (fun _ => ⟨@h.2 _,@k.2 _⟩)
  inf x y := ⟨x.G ∩ y.G,x.M ∩ y.M⟩
  inf_le_left _ _ := ⟨Set.inter_subset_left,Set.inter_subset_left⟩
  inf_le_right _ _ := ⟨Set.inter_subset_right,Set.inter_subset_right⟩
  le_inf _ _ _ h k := ⟨Set.subset_inter h.1 k.1,Set.subset_inter h.2 k.2⟩

instance : Mul (Profile α) := ⟨fun x y => ⟨x.pre y.G,x.M ∪ y.M⟩⟩
instance : One (Profile α) := ⟨⟨Set.univ,∅⟩⟩

@[simp] theorem mul_G : (a * b).G = a.pre b.G := rfl
@[simp] theorem mul_M : (a * b).M = a.M ∪ b.M := rfl
@[simp] theorem inf_G : (a ⊓ b).G = a.G ∩ b.G := rfl
@[simp] theorem inf_M : (a ⊓ b).M = a.M ∩ b.M := rfl
@[simp] theorem one_G : (1 : Profile α).G = Set.univ := rfl
@[simp] theorem one_M : (1 : Profile α).M = ∅ := rfl

theorem pre_mul : (a * b).pre q = a.pre (b.pre q) := by
  apply Set.ext
  intro e
  simp [pre]
  grind

theorem pre_inf : (a ⊓ b).pre q = a.pre q ∩ b.pre q := by
  apply Set.ext
  intro e
  simp [pre]
  grind

instance : Monoid (Profile α) where
  mul_assoc x y z := by
    apply ext
    · rw [mul_G,pre_mul,mul_G x,mul_G y z]
      exact fun _ => Iff.rfl
    · simp [or_assoc]
  one_mul x := by apply ext <;> simp [pre]
  mul_one x := by apply ext <;> simp [pre]

theorem idem : a * a = a := by
  apply ext <;> simp [pre]

theorem left_regular : a * b * a = a * b := by
  apply ext <;> simp [pre]
  grind

theorem mul_inf : a * (b ⊓ d) = a * b ⊓ a * d := by
  apply ext <;> simp [pre] <;> grind

theorem inf_mul : (a ⊓ b) * d = a * d ⊓ b * d := by
  apply ext <;> simp [pre] <;> grind

-- 零轮或正轮。所有正次数重复的顺序摘要相同。
theorem repeat_pos (n : Nat) : a ^ (n + 1) = a := by
  induction n with
  | zero => exact pow_one a
  | succ n ih => rw [pow_succ,ih,idem]

theorem loop_unfold : 1 ⊓ a = 1 ⊓ (a * (1 ⊓ a)) := by
  rw [mul_inf,mul_one,idem,inf_idem]

theorem pre_loop : (1 ⊓ a).pre q = q ∩ a.pre q := by
  rw [pre_inf]
  simp [pre]

theorem loop_mul_loop : (1 ⊓ a) * (1 ⊓ b) = 1 ⊓ (a ⊓ b) := by
  apply ext <;> simp [pre]

end Profile

open Renew (Cursor OK)

def profile (d : Summary) : Profile Slot := ⟨guarantees d,{c | c ∈ d.must}⟩

theorem profile_empty : profile {} = 1 := by
  apply Profile.ext <;> simp [profile,guarantees,allows]

theorem profile_seq (a b : Summary) : profile (seq a b) = profile a * profile b := by
  apply Profile.ext
  · exact fun _ => seq_iff
  · simp [profile,seq]

theorem profile_branch (a b : Summary) : profile (branch a b) = profile a ⊓ profile b := by
  apply Profile.ext
  · exact fun _ => branch_iff
  · simp [profile,branch]

theorem profile_loop (a : Summary) : profile (loop a) = 1 ⊓ profile a := by
  apply Profile.ext <;> simp [profile,guarantees,loop,allows]

-- X 和 loop X 的 G 完全相同，接上同一个后缀 B 却可能得出相反的顺序判决。
theorem order_alone_insufficient (c p : Slot) (ne : c ≠ p) :
    let x := single [.use (.slot c) .free]
    let b := single [.use (.slot p) .free]
    guarantees x = guarantees (loop x) ∧
      allows (seq x b) c p = true ∧ allows (seq (loop x) b) c p = false := by
  refine ⟨rfl,?_,?_⟩ <;> simp [seq,single,loop,allows,ne]

-- 第 16 节的反向集合运算恰好对应单条依赖的正向执行。
theorem wp_profile (a : Summary) (q : Set (Slot × Slot)) :
    Contract.wp (advance a) (accepts q) = accepts ((profile a).pre q) := by
  funext e
  apply propext
  cases e with
  | done => exact ⟨fun _ => trivial,fun _ => ⟨.done,rfl,trivial⟩⟩
  | pending c p => exact wp_pending a q c p

theorem covers_iff {s u : Cursor} {d : Summary} :
    Covers s u d ↔ cross s ⊆ (profile d).pre (cross u) := by
  rw [covers_contract,Contract.preserves_iff]
  simp only [and_true,forall_const,wp_profile]
  constructor
  · rintro h ⟨c,p⟩ edge
    exact h (.pending c p) edge
  · intro h e
    cases e with
    | done => exact id
    | pending c p => exact @h (c,p)

theorem describe_pre {s u : Cursor} {p : Code} {d : Summary}
    (initial : OK s) (pass : Nested.describe s p = some (u,d)) :
    cross s ⊆ (profile d).pre (cross u) :=
  covers_iff.mp (Nested.coverage initial pass).2

end SHITalgebra.E.Dep.Flow.ReleaseOrder
