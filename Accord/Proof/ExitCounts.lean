import Accord.Proof.ExitPaths
import Accord.Proof.ReturnStatus

/-! 由投影闭合推出实际完成帧的责任。活名字和空列占位都计为一份。
    默认堆单独保留，其他责任恰好属于归还形参或结果。 -/
namespace Accord.ExitPorts
open Run SHITalgebra NameBalance Projection

variable {i k : Nat} {keep : Passing → Bool} {ms : List Passing}

theorem below (lt : i < k) : i ∉ parameters keep k ms := by
  induction ms generalizing k with
  | nil => simp [parameters]
  | cons m ms ih =>
    rw [parameters]
    have unused := ih (k := k+1) (by omega)
    split <;> simp [unused,Nat.ne_of_lt lt]

theorem positions (keep : Passing → Bool) (k i : Nat) (ms : List Passing) :
    (parameters keep k ms).count (k+i) = if ms[i]?.any keep then 1 else 0 := by
  induction ms generalizing k i with
  | nil => simp [parameters]
  | cons m ms ih =>
    rw [parameters]
    cases i with
    | zero =>
      have cnt := List.count_eq_zero_of_not_mem (below (i := k) (k := k+1)
        (ms := ms) (keep := keep) (by omega))
      cases e : keep m <;> simp [e,cnt]
    | succ i =>
      have eq := ih (k+1) i
      rw [show k+1+i = k+(i+1) by omega] at eq
      cases e : keep m <;> simp [eq]

private theorem replay_empty {p : Code} {xs : List Accord.Op} {dest}
    (ok : p.project.check) (path : ExecutionPath p xs dest) :
    ∃ b ys, Replay.run {} (xs.flatMap Op.effects) = some (b,ys) ∧ b.frame = Owner.Frame.start := by
  obtain ⟨b,ys,hit,cert⟩ := Replay.checked_any ok path.project
  have adv := Replay.advance hit
  have built := E.Program.check_iff.mp cert
  simp only [E.build,adv] at built
  exact ⟨b,ys,hit,by simpa using built⟩

variable {code : CheckedProcedures} {n d : Nat} {p : Procedure} {a b f g : Frame}
    {args : List Input.Arg} {cross : Bool} {xs : List Accord.Op}

private theorem begins {p : Code} {dest} (path : ExecutionPath p xs dest)
    (h : stops p) : ∃ spec rest, xs = .host spec none :: rest ∧ spec.model.isEmpty := by
  induction path with
  | @block ops =>
    cases ops with
    | nil => contradiction
    | cons op xs =>
      cases op <;> try contradiction
      case host s opt =>
        cases opt <;> first | contradiction | exact ⟨_,_,rfl,h⟩
  | next _ _ first _ =>
    obtain ⟨spec,rest,rfl,no⟩ := first h
    exact ⟨_,_,rfl,no⟩
  | skip _ first => exact first h
  | _ => contradiction

private theorem no_host {ps d sub spec rest} (h : spec.model.isEmpty)
    (walk : Walk ps d sub a f (.host spec none::rest) g) : False := by
  generalize shape : (Accord.Op.host spec none::rest) = ops at walk
  induction walk with
  | nil => contradiction
  | clock _ _ _ ih | test _ _ _ ih => exact ih shape
  | one _ _ ok _ _ =>
    cases shape
    simp only [Acceptance.step,executeOp,h] at ok
    repeat' first | contradiction | split at ok

def root (cross : Bool) (i : Nat) : Int := if i = 0 ∧ cross then 1 else 0

private theorem entry (mix : MixedInputs f b args cross) (modes : args.map Prod.fst = p.modes)
    (i : Nat) : count b i = root cross i + credit (start p) i := by
  rw [PortScan.input_counts mix,modes]
  simp only [credit,start,List.count_nil]
  cases i with
  | zero =>
    have cnt := List.count_eq_zero_of_not_mem (below (i := 0) (k := 1)
      (ms := p.modes) (keep := Passing.heap) (by decide))
    simp [root,PortScan.inputs,cnt]
  | succ j =>
    have atJ := positions Passing.heap 1 j p.modes
    rw [Nat.add_comm 1] at atJ
    simp [PortScan.inputs,root,atJ]
    split <;> rfl

private theorem columns {s : State}
    (w : Walk code.items d (Access.Verified code n (d+1)) a f xs g)
    (before : s.fields = ResultPorts.owners (f.bundle.getD [])) :
    (xs.foldl advance s).fields = ResultPorts.owners (g.bundle.getD []) := by
  induction w generalizing s with
  | nil => exact before
  | clock _ clock _ ih =>
    unfold tick at clock
    split at clock
    · contradiction
    cases clock; exact ih before
  | test _ test _ ih =>
    unfold popCond at test
    obtain ⟨⟨_,_⟩,hit,eq⟩ := Physical.bind_ok test
    cases eq
    rw [Physical.popInt_shape hit] at ih
    exact ih before
  | @one _ op _ _ _ bound route ran _ ih =>
    rw [List.foldl_cons]
    apply ih
    rw [((Entry.completed bound route ran).ifPost Entry.child_returns).bundle]
    cases op <;> try exact before
    case port op => cases op <;> exact before
    case gather => rfl

def claims (args : List Input.Arg) (output : Option Nat) (g : Frame) : List Nat :=
  parameters returned 1 (args.map Prod.fst) ++ output.toList ++ ResultPorts.owners (g.bundle.getD [])

structure Exact (args : List Input.Arg) (output : Option Nat) (cross : Bool) (g : Frame) : Prop where
  counts : ∀ i, count g i = root cross i + ((claims args output g).count i : Int)
  distinct : (claims args output g).Nodup

/-- 从同一条执行路径同时读取静态出口、实际资源列与名字差额。
    端口可以临时改变差额，只在完整路径的出口核对净值。 -/
theorem completed_path (checked : check p)
    (child : Access.Verified code n d p f)
    (ran : executeCode code.items d p.code f = .ok g) :
    ∃ xs, ExecutionPrefix p.code xs ∧ Closed (expected p) (xs.foldl advance (start p)) ∧
      (f.bundle = none → (xs.foldl advance (start p)).fields = ResultPorts.owners (g.bundle.getD [])) ∧
      ∀ j, count g j = count f j - PortScan.bump j xs := by
  cases n with
  | zero => rw [Access.Verified] at child; contradiction
  | succ n =>
    obtain ⟨last,ops,ys,pre,walk,ready,_,_,finish⟩ := child.path
    rcases finish with ⟨_,ok,eq,path⟩|⟨_,bad,_⟩
    case inr => rw [ran] at bad; contradiction
    rw [ran] at ok; cases ok
    have unblocked : balanced p := (Bool.or_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp checked).2).resolve_left fun yes => by
      obtain ⟨spec,rest,head,dead⟩ := begins path yes
      have active := walk.walk
      rw [head] at active
      exact no_host dead active
    have final := checked_path unblocked path
    obtain ⟨cur,zs,replay,empty⟩ := replay_empty (code.projected _ child.member) path
    have occ := occupancy walk.walk (CheckedProcedures.handoff_prefix child.member pre) replay ready
    refine ⟨ops,pre,final,?_,?_⟩
    · intro init
      rw [eq]
      apply columns walk.walk
      rw [init]
      rfl
    intro j
    specialize occ j
    rw [empty] at occ
    change count last j = 0 + (count f j - 0 - PortScan.bump j ops) at occ
    rw [eq]
    change count last j = _
    omega

/-- 返回前的实帧与投影共享同一条执行路径，无须假设父过程已经成功接收。 -/
theorem exact_exit {caller : Frame} {label : String}
    (checked : check p)
    (modes : args.map Prod.fst = p.modes)
    (enterOk : enter f args cross = .ok (caller,b))
    (child : Access.Verified code n d p (stamp b label))
    (ran : executeCode code.items d p.code (stamp b label) = .ok g) :
    Exact args p.output cross g := by
  obtain ⟨xs,_,final,cols,occ⟩ := completed_path checked child ran
  have field := cols (Access.enter_shape enterOk).2.1
  have all : claims args p.output g = expected p ++ (xs.foldl advance (start p)).fields := by
    rw [claims,expected,modes,field]
  refine ⟨?_,by rw [all]; exact final.distinct⟩
  intro j
  rw [all,←final.counts,block_credit,occ]
  change count b j - PortScan.bump j xs = _
  rw [entry (enter_mixed enterOk).2 modes j]
  omega

private theorem no_fields {s : State} (init : s.fields = []) (plain : ∀ op ∈ xs, ordinary op) :
    (xs.foldl advance s).fields = [] := by
  induction xs generalizing s with
  | nil => exact init
  | cons op xs ih =>
    apply ih _ (fun x m => plain x (.tail _ m))
    have yes := plain op (.head _)
    cases op <;> try exact init
    case port op => cases op <;> exact init
    case gather => exact List.isEmpty_iff.mp yes

theorem standalone_counts (plain : standalone p) (startEmpty : ∀ j, count f j = 0)
    (verified : Access.Verified code n d p f)
    (ran : executeCode code.items d p.code f = .ok g) : ∀ j, count g j = 0 := by
  obtain ⟨xs,pre,final,_,occ⟩ := completed_path (code.exits _ verified.member) verified ran
  simp only [standalone,Bool.and_eq_true,List.isEmpty_iff] at plain
  have fields := no_fields (s := start p) rfl (pre.allOps plain.2)
  intro j
  have bill := final.counts j
  rw [block_credit,fields,plain.1.2,credit,plain.1.1] at bill
  change (0 : Int) - 0 - PortScan.bump j xs = 0 at bill
  rw [occ,startEmpty]
  omega

end Accord.ExitPorts
