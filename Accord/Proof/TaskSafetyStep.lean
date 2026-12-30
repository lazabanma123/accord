import Accord.Proof.TaskSafetyCall
import Accord.Proof.TaskSafetyVisit
import Accord.Proof.TaskSafetyOrdinary

/-! 普通操作、部分应用、隔离闭包和直接调用共用同一静态复核。
    从真实步前位置取权限和占用计数，只有在需要后继状态时才使用成功条件。 -/
namespace Accord.TaskSafety
open Run Run.Physical Run.Entry Lower Acceptance

def Valid (table : Table) (ps : Array Procedure) :=
  ∀ p ∈ ps, validate table p

def Offers (table : Table) (code : CheckedProcedures) (d : Nat) :=
  ∀ ⦃p f g P⦄, Access.Verified code (128-d) (d+1) p f →
    Fits P p.modes (table.entry p.name p.modes) f →
    executeCode code.items (d+1) p.code f = .ok g →
    Fits P p.modes (report table p).total g

variable {P : Outside} {table : Table} {code : CheckedProcedures}
    {p : Procedure} {root f g : Frame} {d n : Nat} {s : State} {op : Op}

theorem provisions (pass : Valid table code.items) (mem : p ∈ code.items) :
    (report table p).safe ∧
      (report table p).total ⊆ table.result p.name ∧
      ∀ e ∈ (report table p).total, e.exportable p.modes := by
  have ok := (Bool.and_eq_true_iff.mp (pass p mem)).1
  simp only [Bool.and_eq_true] at ok
  exact ⟨ok.1.1,fun e h => List.contains_iff_mem.mp (List.all_eq_true.mp ok.1.2 e h),
    List.all_eq_true.mp ok.2⟩

private theorem unchanged (h : Fits P p.modes s f)
    {t k} (env : g.env = f.env) (heap : g.heap = f.heap)
    (tasks : g.pending = f.pending) (vacant : g.vacant = f.vacant) :
    Fits P p.modes (advance table s (.apply t k)) g := by
  apply (h.same tasks vacant env heap).relax
  intro e hit
  exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨e,hit,rfl⟩)

private theorem transition (checked : Valid table code.items)
    (offer : Offers table code d) (v : Access.Verified code (n+1) d p root)
    (depth : d ≤ 128) (here : Before code.items d p.code root op f)
    (input : Fits P p.modes s f) (pass : permits table s op)
    (ok : step code.items d f op = .ok g) :
    Fits P p.modes (advance table s op) g := by
  obtain ⟨valid,w,post,pre⟩ := site v depth here
  obtain ⟨stable,one⟩ := post g ok
  have bound := tracked v here
  have fit := handoff v depth here
  have r := route v depth here
  have holes := (completed bound r ok).changes.vacant
  have balance := Before.balance v depth here ok
  unfold step at ok
  cases r with
  | basic plain => exact local_advance input bound plain pass ok stable pre
  | refused _ reject => rw [reject] at ok; contradiction
  | partialApp _ _ _ loaded save =>
    rw [save] at ok
    cases ok
    obtain ⟨_,_,_,read,pop,_⟩ := loaded
    rw [pop_shape pop,popArgs_shape read]
    exact unchanged input rfl rfl rfl rfl
  | apply _ _ _ _ call _ hand =>
    rw [call] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    have stay := (hand done g ran res).2
    exact unchanged input stay.env stay.heap stay.tasks stay.inactive
  | @invoke args fields t target slots q caller child pick room modes entry _ call proof hand =>
    have hit := Array.find?_some pick
    have id : q.name = t.text := beq_iff_eq.mp hit
    have permit := Access.permit w
    have init := send pass input valid permit pre id modes entry s!"Call {q.name}"
    rw [call] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    obtain ⟨landed,leaveOk,rfl,back⟩ := hand done g ran res
    have childJobs := offer proof init ran
    obtain ⟨_,covers,exported⟩ := provisions checked proof.member
    have allow := (Bool.and_eq_true_iff.mp (code.access _ proof.member)).1
    have start := Access.entered valid permit entry
    have childRun := proof.entry.2.2 ran
    rw [← modes] at allow childRun childJobs exported
    rw [id] at covers
    have whole := (start.stamped _).trans childRun
    have endValid : Access.Keeps p.modes f landed :=
      stable.trans (stable.valid.same rfl rfl rfl rfl)
    have out : Fits P p.modes (advance table s (.invoke t args target fields slots)) landed :=
      restore_tasks pass fit input valid permit entry bound.toWithin allow whole leaveOk back
        endValid holes one pre balance childJobs covers exported
    exact out.same rfl rfl rfl rfl

theorem steps (checked : Valid table code.items) (offer : Offers table code d)
    (v : Access.Verified code (n+1) d p root) (depth : d ≤ 128) :
    Steps code.items d p P root table := by
  intro f op s here input pass
  obtain ⟨valid,w,_,pre⟩ := site v depth here
  obtain ⟨_,path,_⟩ := verified_site v here
  have owns := path.allOps (Bool.and_eq_true_iff.mp (checked p v.member)).2 op (by simp)
  refine ⟨allowed input valid w owns pass ?_,fun _ => transition checked offer v depth here input pass⟩
  rintro t args target fields slots rfl
  intro q a b id modes entry label
  exact ⟨_,send pass input valid (Access.permit w) pre id modes entry label⟩

end Accord.TaskSafety
