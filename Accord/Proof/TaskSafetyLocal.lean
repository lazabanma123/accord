import Accord.IR.TaskSafety
import Accord.Proof.MemoryReady
import Accord.Proof.InputSteps
import Accord.Proof.TaskSafetyEnv

/-! 任务按真实物理槽登记。可见的等待项持有句柄名与可选借读名。
    未移交给子过程的等待项保留在父关系 P 中，子帧对两个端点都没有写权限。 -/
namespace Accord.TaskSafety
open Run Run.Entry Run.Physical Run.Access Lower Acceptance

-- old 保护未传入的任务。borrowed 记录被传入句柄的原始借读端，
-- 只在证明中存在，避免子帧在交回时制造新的外部借读。
structure Outside where
  old : Nat → Option Nat → Prop
  borrowed : Option Nat → Prop

def Shields (ms : List Passing) (f : Frame) (d : Option Nat) :=
  ∀ ⦃v⦄, d = some v → Protected ms f v

def Loan.Refers (l : Loan) (ms : List Passing) (f : Frame) (d : Option Nat) : Prop :=
  match l with
  | .none => d = .none
  | .hidden => Shields ms f d
  | .input x => ∀ ⦃v⦄, d = some v → f.env x = some v

structure Visible (P : Outside) (ms : List Passing) (f : Frame) (k : Nat) (d : Option Nat) (e : Link) : Prop where
  positive : e.handle ≠ 0
  name : f.env e.handle = some k
  active : e.active → e.handle ∉ f.vacant
  source : e.loan.Refers ms f d
  origin : e.loan = .hidden → P.borrowed d

def Fits (P : Outside) (ms : List Passing) (s : State) (f : Frame) :=
  ∀ ⦃k d⦄, (k,d) ∈ f.pending →
    (P.old k d ∧ Protected ms f k ∧ Shields ms f d) ∨ ∃ e ∈ s, Visible P ms f k d e

def Ready (table : Table) (p : Procedure) (f : Frame) :=
  ∃ P, Fits P p.modes (table.entry p.name p.modes) f

def Allowed (table : Table) (f : Frame) : Op → Prop
  | .mem (.move x _) _ => Memory.Idle f x true
  | .mem (.free x) _ | .mem (.write x _) _ | .launch x _ => Memory.Idle f x false
  | .seal _ fields => ∀ x ∈ ResultPorts.owners fields, Memory.Idle f x false
  | .elements (.append _ x ty) _ => ty.resource → Memory.Idle f x false
  | .invoke t args _ fields _ =>
    ∀ ⦃q : Procedure⦄ ⦃a b⦄, q.name = t.text → args.map Prod.fst = q.modes →
      enter f args (Cross q args fields) = .ok (a,b) →
      ∀ label, Ready table q (stamp b label)
  | _ => True

variable {s t : State} {P : Outside} {ms : List Passing} {f g : Frame}
    {op : Op} {table : Table} {k x : Nat} {d : Option Nat} {e : Link}

theorem empty_start {p} (e : f.pending = []) : Ready table p f :=
  ⟨⟨fun _ _ => False,fun _ => False⟩,by simp [Fits,e]⟩

theorem closure_start {p caller args n ix} (load : Route.spread caller args n = .ok (f,ix)) :
    Ready table p f := by
  rw [Route.spread_shape load]
  exact empty_start rfl

theorem Fits.relax (h : Fits P ms s f) (pass : s ⊆ t) : Fits P ms t f := by
  intro k d mem
  exact (h mem).imp_right fun ⟨l,hit,v⟩ => ⟨l,pass hit,v⟩

theorem Fits.left (h : Fits P ms s f) (t : State) : Fits P ms (s ++ t) f :=
  h.relax fun _ => List.mem_append_left _
theorem Fits.right (s : State) (h : Fits P ms t f) : Fits P ms (s ++ t) f :=
  h.relax fun _ => List.mem_append_right _

theorem Fits.same (h : Fits P ms s f) (p : g.pending = f.pending) (v : g.vacant = f.vacant)
    (env : g.env = f.env) (heap : g.heap = f.heap) : Fits P ms s g := by
  have protect : ∀ i, Protected ms f i → Protected ms g i := by
    intro i q
    exact ⟨by rw [heap]; exact q.live,by rw [env]; exact q.readonly⟩
  intro k d mem
  rw [p] at mem
  rcases h mem with ⟨a,b,c⟩|⟨e,hit,a,b,c,z,origin⟩
  · exact .inl ⟨a,protect _ b,fun _ u => protect _ (c u)⟩
  refine .inr ⟨e,hit,a,by rw [env]; exact b,by rw [v]; exact c,?_,origin⟩
  cases tag : e.loan <;> simp only [tag,Loan.Refers] at z ⊢
  · exact z
  · rw [env]; exact z
  · exact fun _ u => protect _ (z u)

theorem Fits.clock (h : Fits P ms s f) (ok : tick f = .ok g) : Fits P ms s g := by
  unfold tick at ok
  split at ok
  · contradiction
  cases ok
  exact h.same rfl rfl rfl rfl

theorem Fits.test {c} (h : Fits P ms s f) (ok : popCond f = .ok (c,g)) : Fits P ms s g := by
  unfold popCond at ok
  obtain ⟨⟨n,u⟩,pop,eq⟩ := bind_ok ok
  cases eq
  rw [popInt_shape pop]
  exact h.same rfl rfl rfl rfl

theorem Loan.Refers.keep {l pred} (h : Loan.Refers l ms f d) (step : Access.Keeps ms f g)
    (pass : l.all pred) (same : ∀ ⦃y⦄, pred y → g.env y = f.env y) :
    l.Refers ms g d := by
  cases l
  · exact h
  · intro i eq; rw [same pass]; exact h eq
  · exact fun _ u => (step.stable (h u)).1

theorem Loan.Refers.ne {l} (h : Loan.Refers l ms f d) (valid : Access.Valid ms f)
    (write : canWrite ms x) (slot : f.env x = some k) (safe : l.all (· != x)) :
    d ≠ some k := by
  intro eq
  cases l with
  | none => change d = .none at h; simp [h] at eq
  | hidden => exact (h eq).ne write slot rfl
  | input y => have same := valid.unique write slot (h eq); simp [Loan.all,same] at safe

theorem notVacant (name : f.env x = some k) (one : NameBalance.count f x ≤ 1) : x ∉ f.vacant := by
  simp [NameBalance.count,NameBalance.mark,name] at one
  exact fun mem => by have := List.count_pos_iff.mpr mem; omega

theorem idle {moving : Bool} (h : Fits P ms s f) (valid : Access.Valid ms f)
    (write : canWrite ms x) (pass : ∀ e ∈ s, e.loan.all (· != x) ∧ (moving = false → e.handle ≠ x)) :
    Memory.Idle f x moving := by
  intro i atX
  have both : ∀ k d, (k,d) ∈ f.pending → d ≠ some i ∧ (moving = false → k ≠ i) := by
    intro key src mem
    rcases h mem with ⟨_,b,c⟩|⟨link,hit,v⟩
    · exact ⟨fun eq => (c eq).ne write atX rfl,fun _ => b.ne write atX⟩
    obtain ⟨free,unique⟩ := pass link hit
    exact ⟨v.source.ne valid write atX free,fun no eq => unique no
      (valid.unique write atX (eq ▸ v.name)).symm⟩
  constructor
  · apply List.any_eq_false.mpr
    rintro ⟨k,d⟩ mem
    simp [(both k d mem).1]
  intro no
  apply List.lookup_eq_none_iff.mpr
  rintro ⟨k,d⟩ mem
  simp [Ne.symm ((both k d mem).2 no)]

theorem clear {j} (idle : Memory.Idle f x false) (slot : f.env x = some j) :
    f.pending.any (fun (h,b) => h == j || b == some j) = false := by
  obtain ⟨readers,handle⟩ := idle j slot
  apply List.any_eq_false.mpr
  rintro ⟨k,dep⟩ mem
  have noHandle := List.lookup_eq_none_iff.mp (handle rfl) (k,dep) mem
  have noReader := List.any_eq_false.mp readers (k,dep) mem
  simp at noHandle noReader
  simp [Ne.symm noHandle,noReader]

theorem permit_each (pass : permits table s op) (hit : e ∈ s) : e.permits table op :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).1 e hit

theorem allowed (h : Fits P ms s f) (valid : Access.Valid ms f) (write : respects ms [] op)
    (owns : ownsHandle ms op) (pass : permits table s op)
    (call : ∀ t args target fields slots, op = .invoke t args target fields slots → Allowed table f op) :
    Allowed table f op := by
  cases op <;> try trivial
  case invoke => exact call _ _ _ _ _ rfl
  case launch =>
    apply idle h valid owns
    intro l hit
    have safe := permit_each pass hit
    simp [Link.permits,keepName] at safe
    exact ⟨safe.2,fun _ => safe.1⟩
  case mem i _ =>
    cases i <;> try trivial
    case write =>
      apply idle h valid (by simpa [respects] using write)
      intro l hit
      have safe := permit_each pass hit
      simp [Link.permits] at safe
      exact ⟨safe.2,fun _ => safe.1⟩
    case free =>
      apply idle h valid (by simpa [respects] using write)
      intro l hit
      have safe := permit_each pass hit
      simp [Link.permits,keepName] at safe
      exact ⟨safe.2,fun _ => safe.1⟩
    case move =>
      simp [respects] at write
      apply idle h valid write.1
      intro l hit
      refine ⟨?_,by simp⟩
      have safe := (Bool.and_eq_true_iff.mp (permit_each pass hit)).2
      cases tag : l.loan <;> simp [Loan.all,tag,keepName] at safe ⊢
      exact safe.1
  case «seal» =>
    intro i m
    simp [respects] at write
    apply idle h valid (write.2 i m)
    intro l hit
    have safe := permit_each pass hit
    simp [Link.permits,keepName] at safe
    refine ⟨?_,fun _ eq => safe.1 (eq.symm ▸ m)⟩
    cases tag : l.loan <;> simp [tag,Loan.all,keepName] at safe ⊢
    exact fun eq => safe.2 (eq.symm ▸ m)
  case elements e _ =>
    cases e <;> try trivial
    intro owns
    simp [respects,owns] at write
    apply idle h valid write.2
    intro l hit
    have safe := permit_each pass hit
    cases tag : l.loan <;> simp [Link.permits,Loan.all,tag,keepName,owns] at safe ⊢ <;> grind

private theorem memory {i label} (ok : Run.memory f i label = .ok g) :
    g.pending = f.pending := by
  cases i <;> simp only [Run.memory,pure_bind] at ok
  all_goals
    repeat' first
    | contradiction
    | (cases ok; rfl)
    | (obtain ⟨⟨_,r⟩,pop,k⟩ := bind_ok ok; clear ok
       rw [popInt_shape pop] at k; try dsimp only at k
       revert k; intro ok)
    | (obtain ⟨_,_,k⟩ := bind_ok ok; clear ok; revert k; intro ok)
    | split at ok

private theorem children {id label} (ok : releaseChildren f id label = .ok g) :
    g.pending = f.pending := by
  obtain ⟨_,eq⟩ := releaseChildren_exact f id label
  rw [eq] at ok
  split at ok
  · cases ok; rfl
  · contradiction

private theorem duplicate {src x label msg} (ok : Run.duplicate f src x label msg = .ok g) :
    g.pending = f.pending := by
  unfold Run.duplicate at ok
  split at ok
  · cases ok; rfl
  obtain ⟨_,read,create⟩ := bind_ok ok
  exact (memory create).trans (memory read)

def Survives (f : Frame) (k : Nat) : Op → Prop
  | .host spec active => spec.sync → f.env (active.getD 1) = some k → active.any (f.vacant.contains ·)
  | _ => True

def Status (table : Table) (s : State) (P : Outside) (ms : List Passing) (f g : Frame) (op : Op) :=
  ∀ ⦃k d⦄, (k,d) ∈ g.pending → ((k,d) ∈ f.pending ∧ Survives f k op) ∨
    ∃ e ∈ fresh table s op, Visible P ms g k d e

private theorem launched {id src} (pass : permits table s (.launch id src))
    (ok : launch f id (src.filter fun x => !f.vacant.contains x) = .ok g) :
    Status table s P ms f g (.launch id src) := by
  unfold launch at ok
  obtain ⟨_,key,rest⟩ := bind_ok ok
  obtain ⟨dep,read,last⟩ := bind_ok rest
  split at last
  · contradiction
  cases last
  intro k d mem
  rcases List.mem_cons.mp mem with eq|old
  · cases eq
    refine .inr ⟨_,List.mem_singleton_self _,?_,(live_ok key).1,by simp,?_,?_⟩
    · simpa using (Bool.and_eq_true_iff.mp pass).2
    · cases src with
      | none => cases read; rfl
      | some x =>
        by_cases vacant : x ∈ f.vacant
        · simp [vacant,Option.filter,Option.mapM] at read
          cases read; intro v heq; contradiction
        have live : (some x).filter (fun x => !f.vacant.contains x) = some x := by
          simp [Option.filter,vacant]
        rw [live] at read
        unfold Option.mapM at read
        obtain ⟨_,slot,ret⟩ := bind_ok read
        cases ret
        intro v heq
        cases heq
        exact (live_ok slot).1
    · cases src <;> intro eq <;> contradiction
  exact .inl ⟨old,trivial⟩

private theorem waited {id} (ok : waitTask f id = .ok g) (mem : (k,d) ∈ g.pending) :
    (k,d) ∈ f.pending ∧ f.env id ≠ some k := by
  unfold waitTask at ok
  obtain ⟨_,read,rest⟩ := bind_ok ok
  repeat' first | contradiction | split at rest
  all_goals
    cases rest
    obtain ⟨hit,ne⟩ := List.mem_filter.mp mem
    exact ⟨hit,by simp at ne; simp [(live_ok read).1,Ne.symm ne]⟩

private theorem host {ps depth run spec active}
    (ok : executeOp ps depth run f (.host spec active) = .ok g) :
    Status table s P ms f g (.host spec active) := by
  simp only [executeOp] at ok
  split at ok
  all_goals try contradiction
  split at ok
  · rename_i hit
    cases ok
    exact fun _ _ mem => .inl ⟨mem,fun _ _ => hit⟩
  repeat' first | contradiction | split at ok
  all_goals
    try
      obtain ⟨b,wait,eq⟩ := bind_ok ok
      cases eq
      intro k d mem
      obtain ⟨m,ne⟩ := waited wait mem
      exact .inl ⟨m,fun _ yes => (ne yes).elim⟩
  all_goals
    rename_i no
    cases ok
    exact fun _ _ mem => .inl ⟨mem,fun e => (no e).elim⟩

theorem basic {ps d run} (pass : permits table s op) (plain : ordinary op)
    (ok : executeOp ps d run f op = .ok g) : Status table s P ms f g op := by
  cases op
  case apply | invoke => contradiction
  case host => exact host ok
  case' text op => cases op
  case' mem i _ => cases i
  case' floating _ op => cases op
  all_goals try simp only [executeOp,bind_pure] at ok
  case launch => exact launched pass ok
  all_goals
    suffices eq : g.pending = f.pending from fun _ _ mem => .inl ⟨eq ▸ mem,trivial⟩
  case storage => exact (storage_preserved ok).1
  case elements => exact (elements_preserved ok).1
  case duplicate => exact duplicate ok
  case «seal» => exact (packed_preserved ok).1
  case openCell => exact (unpacked_preserved ok).1
  case fresh | acquire | read | create | move | write => exact memory ok
  case free =>
    obtain ⟨_,r,m⟩ := bind_ok ok
    exact (memory m).trans (children r)
  all_goals
    repeat' first
    | contradiction
    | (cases ok; rfl)
    | split at ok
    | (obtain ⟨⟨z,rr⟩,step,k⟩ := bind_ok ok
       clear ok
       first
       | rw [popInt_shape step] at k; try dsimp only at k
         revert k; intro ok
       | rw [popArgs_shape step] at k; try dsimp only at k
         revert k; intro ok
       | rw [pop_shape step] at k; cases z <;> dsimp only at k <;> revert k <;> intro ok)
    | (obtain ⟨_,_,k⟩ := bind_ok ok; cases k; rfl)

end Accord.TaskSafety
