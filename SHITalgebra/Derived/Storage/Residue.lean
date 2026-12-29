import SHITalgebra.Core.Borrow.SharedScope
import SHITalgebra.Core.Control.Join

/-! 部分清理后，把仍然有效的检查状态保存成有限数据。
退出路径各自保留已生成的指令，后续块只接收一份外层状态。 -/
namespace SHITalgebra.Owner.Residue
open Creation SharedScope

-- 只保留仍有绑定的名字。两臂使用同一份候选名单。
private def pack (f : Nat → Option Slot) : List Nat → List (Nat × Slot)
  | [] => []
  | n :: ns =>
    match f n with
    | none => pack f ns
    | some s => (n, s) :: pack f ns

private theorem unpack (f : Nat → Option Slot) (ns : List Nat) (x : Nat) :
    (pack f ns).lookup x = if x ∈ ns then f x else none := by
  induction ns with
  | nil => simp [pack]
  | cons n ns ih =>
    cases atN : f n <;>
      simp only [pack, atN, List.lookup_cons, ih, List.mem_cons] <;>
      by_cases eq : x = n <;> simp [eq, atN]
    rw [beq_eq_false_iff_ne.mpr eq]

structure Snapshot where
  owners : List (Name × Slot)
  refs : List (Alias × Slot)
  history : History
  deriving Repr, DecidableEq

def Snapshot.restore (s : Snapshot) : State where
  env x := s.owners.lookup x
  table := { live := fun r => decide (r ∈ s.history.created), refs := fun a => s.refs.lookup a }
  history := s.history

def Within (st : State) (aliases : List Alias) : Prop :=
  ∀ a, a ∉ aliases → st.table.refs a = none

-- 名单漏掉活的所有者时拒绝。别名的有限上界从入口传递。
def capture (st : State) (names : List Name) (aliases : List Alias) : Option Snapshot :=
  if ∀ r ∈ st.history.created, ∃ x ∈ names, st.env x = some r then
    some ⟨pack st.env names, pack st.table.refs aliases, st.history⟩
  else none

variable {st out : State} {names : List Name} {aliases : List Alias} {s : Snapshot}

theorem restore_capture (ok : OK st) (bound : Within st aliases)
    (pass : capture st names aliases = some s) : s.restore = st := by
  unfold capture at pass
  split at pass
  case isFalse => contradiction
  rename_i covered
  cases pass
  have env : (fun x => (pack st.env names).lookup x) = st.env := by
    funext x
    rw [unpack]
    split
    · rfl
    · rename_i absent
      cases found : st.env x with
      | none => rfl
      | some r =>
        have live := (ok.owns.cover r).mpr ⟨x, found⟩
        obtain ⟨y, mem, other⟩ := covered r ((ok.recorded.cover r).mpr live)
        exact (absent ((ok.owns.unique other found) ▸ mem)).elim
  have refs : (fun a => (pack st.table.refs aliases).lookup a) = st.table.refs := by
    funext a
    rw [unpack]
    split
    · rfl
    · exact (bound a (by assumption)).symm
  have live : (fun r => decide (r ∈ st.history.created)) = st.table.live := by
    funext r
    exact Bool.eq_iff_iff.mpr (by simp [ok.recorded.cover r])
  simp only [Snapshot.restore, env, refs, live]

-- 生成的清理只有槽位释放，不会引入新的底层别名。
private theorem free_bound {t u : Table} {slots : List Slot}
    (ran : execute Table.step t (Bundle.frees slots) = some u) :
    ∀ a, t.refs a = none → u.refs a = none := by
  induction slots generalizing t with
  | nil => cases ran; exact fun _ absent => absent
  | cons r slots ih =>
    change execute Table.step t (.use (.slot r) .free :: Bundle.frees slots) = _ at ran
    cases live : t.live r <;> simp [execute, Table.step, Table.lookup, live] at ran
    intro a absent
    exact ih ran a (by simp [Table.applyAt, absent])

private theorem finish_bound {locals : List Name} {fields : Bundle.Fields} {ops : List Op}
    (ok : OK st) (bound : Within st aliases) (pass : finish st locals fields = some (out, ops)) :
    Within out aliases := by
  obtain ⟨⟨_, _⟩, gen, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_, ran, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  obtain ⟨_, _, _, _, code⟩ := Bundle.generate_sound ok.owns gen
  rw [code] at ran
  exact fun a absent => free_bound ran a (bound a absent)

theorem compile_bound {events : List Event} {fields : Bundle.Fields} {ops : List Op}
    (ok : OK st) (bound : Within st aliases) (pass : compile st events fields = some (out, ops)) :
    Within out aliases := by
  obtain ⟨_, scanned, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨_, _⟩, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨_, _⟩, exit, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  obtain ⟨ready, ran⟩ := scan_sound ok scanned
  exact finish_bound ready (fun a absent => (frame_effect ran).2 a (bound a absent)) exit

structure Joined where
  left : List Op
  right : List Op
  remaining : Snapshot

def Joined.branch (j : Joined) (b : Bool) := if b then j.left else j.right

def combine (paths : Bool → Path) (names : List Name) (aliases : List Alias) :
    Option Joined := do
  let l ← capture (paths true).1 names aliases
  let r ← capture (paths false).1 names aliases
  if l = r then some ⟨(paths true).2, (paths false).2, l⟩ else none

variable {paths : Bool → Path} {j : Joined}

theorem combine_sound (pass : combine paths names aliases = some j) (b : Bool)
    (ok : OK (paths b).1) (bound : Within (paths b).1 aliases) :
    j.remaining.restore = (paths b).1 ∧ j.branch b = (paths b).2 := by
  obtain ⟨l, left, tail⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨r, right, gate⟩ := Option.bind_eq_some_iff.mp tail
  split at gate
  case isFalse => contradiction
  rename_i eq
  subst r
  cases gate
  cases b
  · exact ⟨restore_capture ok bound right, rfl⟩
  · exact ⟨restore_capture ok bound left, rfl⟩

-- 只要名字列表覆盖活槽，有限比较就精确判定两个出口的检查状态是否相同。
theorem combine_iff (ok : ∀ b, OK (paths b).1) (bound : ∀ b, Within (paths b).1 aliases)
    (covered : ∀ b, ∀ r ∈ (paths b).1.history.created, ∃ x ∈ names, (paths b).1.env x = some r) :
    (combine paths names aliases).isSome = true ↔ (paths true).1 = (paths false).1 := by
  constructor
  · intro someResult
    obtain ⟨_, pass⟩ := Option.isSome_iff_exists.mp someResult
    exact (combine_sound pass true (ok true) (bound true)).1.symm.trans
      (combine_sound pass false (ok false) (bound false)).1
  · intro same
    unfold combine
    rw [same]
    unfold capture
    rw [ite_eq_left (covered false)]
    simp

-- 允许两臂按各自的顺序清理。只在两条路径都成功退出后比较剩余状态。
def close (plan : Plan) (locals : List Name) (fields : Bundle.Fields)
    (names : List Name) (aliases : List Alias) : Option Joined := do
  let paths ← plan.close locals fields
  combine paths names aliases

variable {h : Heap} {plan : Plan} {arms : Bool → Arm} {visible locals : List Name}
  {fields : Bundle.Fields} {body : List Access}

theorem close_sound (ok : OK st) (bound : Within st aliases)
    (wf : NoFuture h) (proj : project h = st.table)
    (pass : SharedScope.join st arms visible body = some plan)
    (closed : close plan locals fields names aliases = some j) (b : Bool) :
    OK j.remaining.restore ∧ Within j.remaining.restore aliases ∧
    ∃ k, execute Heap.step h (j.branch b) = some k ∧
      project k = j.remaining.restore.table ∧ NoFuture k := by
  obtain ⟨ps, exited, merged⟩ := Option.bind_eq_some_iff.mp closed
  obtain ⟨valid, run⟩ := SharedScope.close_sound ok wf proj pass exited b
  obtain ⟨branch, ready, _⟩ := SharedScope.join_sound ok wf proj pass b
  have covered : Within (ps b).1 aliases := by
    obtain ⟨⟨_, _⟩, done, eq⟩ := Option.bind_eq_some_iff.mp (Plan.closed_arm exited b)
    rw [← Option.some.inj eq]
    exact finish_bound ready (compile_bound ok bound branch) done
  obtain ⟨same, code⟩ := combine_sound merged b valid covered
  rw [same, code]
  exact ⟨valid, covered, run⟩

-- 一份后续编译结果对两个入口都可执行，且还能按同一别名上界继续汇合。
theorem then_sound {events : List Event} {results : Bundle.Fields} {ops : List Op}
    (ok : OK st) (bound : Within st aliases)
    (wf : NoFuture h) (proj : project h = st.table)
    (pass : SharedScope.join st arms visible body = some plan)
    (closed : close plan locals fields names aliases = some j)
    (next : compile j.remaining.restore events results = some (out, ops)) (b : Bool) :
    OK out ∧ Within out aliases ∧
    ∃ k, execute Heap.step h (j.branch b ++ ops) = some k ∧ project k = out.table ∧
      NoFuture k := by
  obtain ⟨ready, covered, mid, ran, same, safe⟩ := close_sound ok bound wf proj pass closed b
  obtain ⟨valid, _, k, done, final, safe'⟩ := compile_sound ready safe same next
  refine ⟨valid, compile_bound ready covered next, k, ?_, final, safe'⟩
  rw [execute_append, ran]
  exact done

end SHITalgebra.Owner.Residue
