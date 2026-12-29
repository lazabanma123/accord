import SHITalgebra.Core.Owner.ReturnBalance
import SHITalgebra.Core.Call.StackCall

/-! 单个整槽返回的函数出口。O 由入口未移交的所有者决定。
这里只核对所有权，读写权限仍由调用边界检查。 -/
namespace SHITalgebra.Owner.ReturnExit
open Aggregate (Value leaves)
open StackCall (retained)
open ReturnBalance

-- 预先确定普通交还的实例。借入的资源仍归调用者，允许其内容按权限改变。
def Due (f : Frame []) (arg : Value) (h : Heap) (s : Slot) (g : Nat) : Prop :=
  h.epoch s = g ∧ ∃ x, retained f arg x = some s

-- 不枚举整个名字空间。可能偏离契约的只有参数名和指令改变绑定的名字。
def fits (f out : Frame []) (arg : Value) (ret : Name) (ops : List Instr) : Bool :=
  (f.env ret).isNone && (out.env ret).isSome &&
  (ops.flatMap touched).all (fun x => (retained f arg x).isNone) &&
  (leaves arg ++ ops.flatMap touched).all (fun x => x == ret || out.env x == retained f arg x)

def check (f : Frame []) (arg : Value) (ret : Name) (ops : List Instr) : Option (Frame []) := do
  let out ← f.advance ops
  if fits f out arg ret ops then some out else none

variable {f out : Frame []} {arg : Value} {ret : Name} {ops : List Instr}
  {h k : Heap} {s g : Nat} {t : Slot × Nat}

theorem check_iff : check f arg ret ops = some out ↔
    f.advance ops = some out ∧ f.env ret = none ∧
    (∀ x ∈ ops.flatMap touched, retained f arg x = none) ∧
    ScopeStack.Only out ret (retained f arg) := by
  have iffFits (pass : f.advance ops = some out) :
      fits f out arg ret ops = true ↔ f.env ret = none ∧
        (∀ x ∈ ops.flatMap touched, retained f arg x = none) ∧
        ScopeStack.Only out ret (retained f arg) := by
    simp only [fits,Bool.and_eq_true,Option.isNone_iff_eq_none,Option.isSome_iff_exists,
      List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨vac,dst⟩,fixed⟩,same⟩
      refine ⟨vac,fixed,dst,fun z diff => ?_⟩
      by_cases mem : z ∈ leaves arg ++ ops.flatMap touched
      · exact (same z mem).resolve_left diff
      simp only [List.mem_append,not_or] at mem
      simpa [retained,mem.1] using (frame_effect (Frame.advance_iff.mp pass)).1 z mem.2
    · rintro ⟨vac,fixed,dst,same⟩
      refine ⟨⟨⟨vac,dst⟩,fixed⟩,fun z _ => ?_⟩
      by_cases eq : z = ret
      · exact .inl eq
      · exact .inr (same z eq)
  constructor
  · intro ok
    obtain ⟨last,step,done⟩ := Option.bind_eq_some_iff.mp ok
    change (if fits f last arg ret ops then some last else none) = some out at done
    split at done
    · cases done
      exact ⟨step,(iffFits step).mp (by assumption)⟩
    · contradiction
  · rintro ⟨step,rest⟩
    exact Option.bind_eq_some_iff.mpr ⟨out,step,by simp [(iffFits step).mpr rest]⟩

-- 已通过结构化调用检查的完整返回路径自动满足上述有限检查。
theorem linked {path : ScopeStack.Path} {code : Structured.Code} {shared excl : List Name}
    (ok : StackCall.link f arg ret path shared excl = some (out,code))
    (seen : Structured.Observe code ops (some .caller)) : check f arg ret ops = some out := by
  obtain ⟨_,fixed,only,typed⟩ := StackCall.linked ok
  have vacant : f.env ret = none := by
    unfold StackCall.link at ok
    split at ok
    · exact (by assumption : Call.Separate f (Lexical.boundary arg) ∧
        f.env ret = none ∧ StackCall.Ready f arg shared excl).2.1
    · contradiction
  refine check_iff.mpr ⟨Structured.checked (typed out) seen,vacant,?_,only⟩
  intro z mem
  obtain ⟨i,hit,use⟩ := List.mem_flatMap.mp mem
  exact fixed seen i hit z use

-- 判断某个实例应该交还，只看入口。实际出口中的 O 必须恰好等于这个集合。
structure Exact (f : Frame []) (arg : Value) (h k : Heap) (t : Slot × Nat) : Prop where
  conserved : Balanced h k t
  ordinary : ∀ i j, other k t i j = 1 ↔ Due f arg h i j

theorem sound (wf : NoFuture h) (entry : project h = f.table)
    (pass : check f arg ret ops = some out) :
    ∃ k r, evalWith Heap.step f.env h ops = some (out.env,k) ∧
      project k = out.table ∧ NoFuture k ∧ out.env ret = some r ∧
      Exact f arg h k (r,k.epoch r) := by
  obtain ⟨advance,vac,fixed,⟨r,dst⟩,only⟩ := check_iff.mp pass
  have typed := Frame.advance_iff.mp advance
  rw [← entry] at typed
  have owns : OwnOK f.env (project h) := entry.symm ▸ f.owns
  obtain ⟨_,k,ran,final,safe⟩ := Owner.sound wf owns typed
  have valid : OwnOK out.env (project k) := final.symm ▸ out.owns
  have kept (z i : Nat) (old : retained f arg z = some i) :
      z ≠ ret ∧ k.epoch i = h.epoch i := by
    have bound : f.env z = some i := by
      unfold retained at old
      split at old
      · contradiction
      · exact old
    have guard : ∀ a ∈ ops, Borrow.Protect z false a := by
      intro a mem
      have absent : z ∉ touched a := fun hit => by
        have clash := fixed z (List.mem_flatMap.mpr ⟨a,mem,hit⟩)
        simp [old] at clash
      cases a <;> simp [touched,Borrow.Protect] at absent ⊢ <;> grind
    obtain ⟨last,run,_,age,_⟩ := Borrow.stable wf owns bound guard typed
    rw [ran] at run
    cases run
    exact ⟨fun eq => by subst z; simp [vac] at bound,age⟩
  refine ⟨k,r,ran,final,safe,dst,balance (segment ran)
    (live_iff.mpr ⟨rfl,(valid.cover r).mpr ⟨ret,dst⟩⟩),?_⟩
  intro i j
  rw [other_iff valid (ret := ret) dst rfl]
  constructor
  · rintro ⟨age,z,diff,now⟩
    have old := (only z diff).symm.trans now
    exact ⟨(kept z i old).2.symm.trans age,z,old⟩
  · rintro ⟨age,z,old⟩
    obtain ⟨diff,eq⟩ := kept z i old
    exact ⟨eq.trans age,z,diff,(only z diff).trans old⟩

-- 新建实例和按所有权移入的实例都不能留在 O 中。
theorem Exact.release (ok : Exact f arg h k t)
    (here : live h s g = 1 ∨ created h k s g = 1)
    (away : ¬ Due f arg h s g) (notResult : (s,g) ≠ t) : freed h k s g = 1 := by
  have no := mt (ok.ordinary s g).mp away
  have eq := ok.conserved s g
  simp only [returned,ite_eq_right notResult] at eq
  omega

theorem Exact.temporary (ok : Exact f arg h k t) (entry : project h = f.table)
    (new : created h k s g = 1) (notResult : (s,g) ≠ t) : freed h k s g = 1 := by
  apply ok.release (.inr new) _ notResult
  rintro ⟨age,z,bound⟩
  unfold retained at bound
  split at bound
  · contradiction
  have hit := (f.owns.cover s).mpr ⟨z,bound⟩
  rw [← entry] at hit
  have old : live h s g = 1 := live_iff.mpr ⟨age,hit⟩
  have limit := (ok.conserved s g).2
  omega

theorem Exact.consumed {x : Name} (ok : Exact f arg h k t) (entry : project h = f.table)
    (bound : f.env x = some s) (taken : x ∈ leaves arg)
    (notResult : (s,h.epoch s) ≠ t) : freed h k s (h.epoch s) = 1 := by
  have hit := (f.owns.cover s).mpr ⟨x,bound⟩
  rw [← entry] at hit
  apply ok.release (.inl (live_iff.mpr ⟨rfl,hit⟩)) _ notResult
  rintro ⟨_,z,held⟩
  unfold retained at held
  split at held
  · contradiction
  next away => exact away (f.owns.unique bound held ▸ taken)

theorem Exact.kept (ok : Exact f arg h k t) (due : Due f arg h s g) :
    returned t s g = 0 ∧ freed h k s g = 0 := by
  have present := (ok.ordinary s g).mpr due
  have eq := ok.conserved s g
  omega

end SHITalgebra.Owner.ReturnExit
