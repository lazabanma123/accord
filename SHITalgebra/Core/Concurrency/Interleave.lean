import SHITalgebra.Core.Concurrency.SplitCommute

/-! 两条有限字节轨迹的交错。按标记分别投影回原列表，保留重复事件与段内顺序。
只要求跨段独立，段内可以反复写入同一字节再读取。 -/
namespace SHITalgebra.Storage.Interleave

open Owner hiding check run
open Split (Event)
open SplitCommute (Observed Tagged event)

def left : List Tagged → List Event
  | [] => []
  | .inl p :: rest => p :: left rest
  | .inr _ :: rest => left rest

def right : List Tagged → List Event
  | [] => []
  | .inl _ :: rest => right rest
  | .inr q :: rest => q :: right rest

def Shuffle (a b : List Event) (t : List Tagged) : Prop :=
  left t = a ∧ right t = b

instance (a b : List Event) (t : List Tagged) : Decidable (Shuffle a b t) := by
  unfold Shuffle
  infer_instance

def Cross (a b : List Event) : Prop :=
  ∀ p ∈ a, ∀ q ∈ b, SplitCommute.Independent p q

def serial (a b : List Event) : List Tagged := a.map .inl ++ b.map .inr

variable {a b : List Event} {t u : List Tagged} {q : Event}

theorem serial_ok (a b : List Event) : Shuffle a b (serial a b) := by
  induction a with
  | nil =>
    induction b with
    | nil => exact ⟨rfl,rfl⟩
    | cons q bs ih => exact ⟨ih.1,congrArg (q :: ·) ih.2⟩
  | cons p rest ih => exact ⟨congrArg (p :: ·) ih.1,ih.2⟩

-- 右侧首事件依次越过剩余左段，不越过右侧的任何事件。
theorem slide (safe : ∀ p ∈ a, SplitCommute.Independent p q)
    (o : Observed) (tail : List Tagged) :
    SplitCommute.run (SplitCommute.step o (.inr q)) (a.map .inl ++ tail) =
      SplitCommute.run o (a.map .inl ++ .inr q :: tail) := by
  induction a generalizing o with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons,List.cons_append]
    change SplitCommute.run (SplitCommute.step (SplitCommute.step o (.inr q)) (.inl p)) _ =
      SplitCommute.run (SplitCommute.step o (.inl p)) _
    rw [← SplitCommute.commute (safe p List.mem_cons_self)]
    exact ih (fun e he => safe e (List.mem_cons_of_mem _ he)) _

theorem normalize (safe : Cross (left t) (right t)) (o : Observed) :
    SplitCommute.run o t = SplitCommute.run o (serial (left t) (right t)) := by
  induction t generalizing o with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | inl p =>
      exact ih (fun e he => safe e (List.mem_cons_of_mem p he)) (SplitCommute.step o (.inl p))
    | inr q =>
      have later : Cross (left rest) (right rest) :=
        fun p hp e he => safe p hp e (List.mem_cons_of_mem q he)
      exact (ih later (SplitCommute.step o (.inr q))).trans
        (slide (fun p hp => safe p hp q List.mem_cons_self) o ((right rest).map .inr))

theorem serialize (safe : Cross a b) (schedule : Shuffle a b t) (o : Observed) :
    SplitCommute.run o t = SplitCommute.run o (serial a b) := by
  obtain ⟨rfl,rfl⟩ := schedule
  exact normalize safe o

theorem agree (safe : Cross a b) (first : Shuffle a b t) (second : Shuffle a b u)
    (o : Observed) : SplitCommute.run o t = SplitCommute.run o u :=
  (serialize safe first o).trans (serialize safe second o).symm

-- 不携带标记的原字节执行也给出相同的存储。单一 acc 不表示两侧的读取结果。
theorem erased (safe : Cross a b) (schedule : Shuffle a b t) (initial : Split.Bytes) :
    ((t.map event).foldl Split.apply initial).data =
      ((a ++ b).foldl Split.apply initial).data := by
  have same : (serial a b).map event = a ++ b := by
    simp [serial,List.map_map,Function.comp_def,event]
  have eq := congrArg Observed.data (serialize safe schedule {data := initial.data})
  rw [SplitCommute.project _ _ initial.acc,SplitCommute.project _ _ initial.acc,same] at eq
  exact eq

theorem member {e : Tagged} (schedule : Shuffle a b t) (mem : e ∈ t) :
    event e ∈ a ++ b := by
  obtain ⟨rfl,rfl⟩ := schedule
  induction t with
  | nil => contradiction
  | cons op rest ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · cases e <;> simp [left,right,event]
    · have old := List.mem_append.mp (ih tail)
      cases op <;> simp only [left,right,List.mem_append,List.mem_cons] <;> grind

variable {env : Env} {f : ViewPins.Frame env} {st out : State} {root x y : Name}
  {ps : Split.Pieces} {first second : SharedView.Code} {plan : Protection.Code}
  {s base : Nat}

-- 左右程序的事件归属由第一层路由核对，不能按调度结果事后重分组。
def separate (base : Nat) (ps : Split.Pieces) (x y : Name) (a b : List Event) : Bool :=
  x != y && a.all (fun p => Split.route base p.addr ps == some x) &&
    b.all (fun q => Split.route base q.addr ps == some y)

theorem cross_of_separate (pass : separate base ps x y a b = true) : Cross a b := by
  simp only [separate,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at pass
  intro p hp q hq
  left
  intro eq
  have atLeft := pass.1.2 p hp
  rw [eq,pass.2 q hq] at atLeft
  exact pass.1.1 (Option.some.inj atLeft.symm)

-- 对同一存储计划分别检查两段。串接字节事件时仍只执行一份分配计划。
theorem compose
    (ha : SplitPins.check f st root ps first plan = some (a,out))
    (hb : SplitPins.check f st root ps second plan = some (b,out)) :
    SplitPins.check f st root ps (.seq first second) plan = some (a ++ b,out) := by
  obtain ⟨s,bind,writer,fa,sep,ca,store⟩ := SplitPins.check_iff.mp ha
  obtain ⟨slot,h,_,fb,_,cb,_⟩ := SplitPins.check_iff.mp hb
  rw [bind] at h
  cases h
  refine SplitPins.check_iff.mpr ⟨s,bind,writer,?_,sep,?_,store⟩
  · simp only [SplitPins.fresh,Bool.and_eq_true] at fa fb ⊢
    exact ⟨fa.1,fa.2,fb.2⟩
  · obtain ⟨inner,entered,aa⟩ := Option.bind_eq_some_iff.mp ca
    obtain ⟨other,again,bb⟩ := Option.bind_eq_some_iff.mp cb
    rw [entered] at again
    cases again
    rw [SharedView.compile,entered]
    simp [SharedView.compile,aa,bb]

theorem checked {part : List Proposal}
    (cover : Covers st) (valid : Valid st) (ok : ViewPins.OK st f)
    (bind : env (f.owner.loans.root root) = some s)
    (ha : SplitPins.check f st root ps first plan = some (a,out))
    (hb : SplitPins.check f st root ps second plan = some (b,out))
    (sep : separate (st.block s).base ps x y a b = true)
    (schedule : Shuffle a b t) (pre : part <+: Protection.erase plan) :
    (∀ o, SplitCommute.run o t = SplitCommute.run o (serial a b)) ∧
    ∃ mid, Storage.run st part = some mid ∧ mid.table.live s = true ∧
      mid.block s = st.block s ∧ ∀ e ∈ t, Split.Contains (st.block s) (event e).addr ∧
        mid.memory (event e).addr = some (st.block s).backing := by
  obtain ⟨slot,mid,_,bound,ran,live,same,_,_,_,paths⟩ :=
    SplitPins.sound cover valid ok (compose ha hb) pre
  rw [bind] at bound
  cases bound
  refine ⟨serialize (cross_of_separate sep) schedule,mid,ran,live,same,?_⟩
  intro e he
  obtain ⟨inside,backed,_⟩ := paths _ (member schedule he)
  exact ⟨inside,backed⟩

end SHITalgebra.Storage.Interleave
