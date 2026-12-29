import SHITalgebra.Core.Borrow.SharedScope

/-! 同层完整退出。先用每个入口自己的依赖检查清理，汇合后只允许普通值读写。
公共检查状态不保存入口环境、表或分配历史。 -/
namespace SHITalgebra.Owner.CommonExit
open Creation SharedScope

structure Summary where
  bindings : View
  order : List Slot
  deriving Repr, DecidableEq

-- 只比较生成器实际发出的释放序列，不能只比较释放后的空表。
private def decode : List Op → Option (List Slot)
  | [] => some []
  | .use (.slot s) .free :: rest => (decode rest).map (s :: ·)
  | _ => none

private theorem decode_sound {ops : List Op} {xs : List Slot} (pass : decode ops = some xs) :
    ops = Bundle.frees xs := by
  fun_induction decode ops generalizing xs with
  | case1 => cases pass; rfl
  | case2 s rest ih =>
    obtain ⟨_, tail, rfl⟩ := Option.map_eq_some_iff.mp pass
    rw [ih tail]
    rfl
  | case3 => contradiction

def preview (st : State) (visible locals : List Name) : Option Summary := do
  let (out, ops) ← finish st locals []
  if out.history.created = [] then
    let slots ← decode ops
    return ⟨view st visible, slots⟩
  else none

def merge (l r : Summary) : Option Summary :=
  if l.order = r.order then some ⟨meet l.bindings r.bindings, l.order⟩ else none

-- 两条出口已经按各自的依赖验证。仅共享释放，不要求把外层资源一同清空。
def mergeFrees (left right : List Op) : Option (List Slot) := do
  let l ← decode left
  let r ← decode right
  let shared ← merge ⟨[], l⟩ ⟨[], r⟩
  return shared.order

private theorem decode_frees (xs : List Slot) : decode (Bundle.frees xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
    change decode (.use (.slot s) .free :: Bundle.frees rest) = _
    simp [decode, ih]

theorem mergeFrees_iff {left right : List Op} {xs : List Slot} :
    mergeFrees left right = some xs ↔ left = Bundle.frees xs ∧ right = Bundle.frees xs := by
  constructor
  · intro pass
    obtain ⟨l, dl, rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨r, dr, rest⟩ := Option.bind_eq_some_iff.mp rest
    by_cases eq : l = r
    · subst r
      simp [merge] at rest
      subst xs
      exact ⟨decode_sound dl, decode_sound dr⟩
    · simp [merge, eq] at rest
  · rintro ⟨rfl, rfl⟩
    simp [mergeFrees, decode_frees, merge]

-- 证明中可以引用原来的状态。运行检查器时只传 Summary。
structure Fits (st : State) (locals : List Name) (s : Summary) : Prop where
  covers : Covers st s.bindings
  exit : ∃ out, finish st locals [] = some (out, Bundle.frees s.order) ∧
    out.history.created = []

variable {st : State} {visible locals : List Name} {s l r : Summary}

theorem preview_sound (pass : preview st visible locals = some s) : Fits st locals s := by
  obtain ⟨⟨out, ops⟩, done, gate⟩ := Option.bind_eq_some_iff.mp pass
  dsimp only at gate
  split at gate
  · obtain ⟨_, code, eq⟩ := Option.bind_eq_some_iff.mp gate
    cases eq
    rw [decode_sound code] at done
    exact ⟨view_covers st visible, out, done, by assumption⟩
  · contradiction

theorem merge_sound {a b : State} (left : Fits a locals l) (right : Fits b locals r)
    (pass : merge l r = some s) : Fits a locals s ∧ Fits b locals s := by
  unfold merge at pass
  split at pass
  · rename_i eq
    cases pass
    have both := meet_covers left.covers right.covers
    exact ⟨⟨both.1, left.exit⟩, ⟨both.2, by simpa only [eq] using right.exit⟩⟩
  · contradiction

-- 两段不同的程序仍各自保留。用数据字段投影出代码，避免闭包捕获整份分支状态。
structure Compiled where
  left : List Op
  right : List Op
  summary : Summary

def Compiled.branch (p : Compiled) (b : Bool) : List Op := if b then p.left else p.right

def prepare (entry : State) (arms : Bool → Arm) (visible locals : List Name) :
    Option Compiled := do
  let (a, left) ← (arms true).run entry
  let l ← preview a visible locals
  let (b, right) ← (arms false).run entry
  let r ← preview b visible locals
  let common ← merge l r
  return ⟨left, right, common⟩

variable {arms : Bool → Arm} {p : Compiled}

theorem prepare_sound (pass : prepare st arms visible locals = some p) (b : Bool) :
    ∃ mid, (arms b).run st = some (mid, p.branch b) ∧ Fits mid locals p.summary := by
  obtain ⟨⟨a, _⟩, left, rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_, l, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨c, _⟩, right, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, r, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, merged, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have both := merge_sound (preview_sound l) (preview_sound r) merged
  cases b
  · exact ⟨c, right, both.2⟩
  · exact ⟨a, left, both.1⟩

def Summary.emitTail (s : Summary) (body : List Access) : Option (List Op) := do
  let ops ← emit s.bindings body
  return ops ++ Bundle.frees s.order

variable {h : Heap} {body : List Access} {tail : List Op}

-- 即使最后都能清空，中途也不能让子槽依赖已死的父槽。
theorem cleanup_prefix {ops first rest : List Op}
    (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (fits : Fits st locals s) (pass : emit s.bindings body = some ops)
    (cut : Bundle.frees s.order = first ++ rest) :
    ∃ k, execute Heap.step h (ops ++ first) = some k ∧
      Bundle.Valid st.history.links (project k) ∧ NoFuture k := by
  obtain ⟨_, mid, ran, same, safe, _⟩ := emit_sound ok fits.covers pass wf proj
  obtain ⟨out, done, _⟩ := fits.exit
  obtain ⟨⟨_, _⟩, gen, later⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp later
  cases eq
  obtain ⟨handoff, _⟩ := Bundle.generate_sound ok.owns gen
  rw [← same, cut] at handoff
  obtain ⟨k, exit, valid, safe'⟩ := Bundle.handoff_prefix safe handoff
  refine ⟨k, ?_, valid, safe'⟩
  rw [execute_append, ran]
  exact exit

-- 任意后来选定的公共读写都不改变出口检查所依赖的表。
theorem tail_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (fits : Fits st locals s) (pass : s.emitTail body = some tail) :
    ∃ k, execute Heap.step h tail = some k ∧ NoFuture k ∧ ∀ slot, k.data slot = none := by
  obtain ⟨ops, shared, eq⟩ := Option.bind_eq_some_iff.mp pass
  cases eq
  obtain ⟨_, mid, ran, same, safe, _⟩ := emit_sound ok fits.covers shared wf proj
  obtain ⟨out, done, cleared⟩ := fits.exit
  obtain ⟨valid, _, k, exit, final, safe', _⟩ := finish_sound ok safe same done
  refine ⟨k, ?_, safe', ?_⟩
  · rw [execute_append, ran]
    exact exit
  · intro slot
    have cover := valid.recorded.cover slot
    rw [cleared, ← final] at cover
    simpa [project] using cover

theorem sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (prepared : prepare st arms visible locals = some p)
    (emitted : p.summary.emitTail body = some tail) (b : Bool) :
    ∃ k, execute Heap.step h (p.branch b ++ tail) = some k ∧
      NoFuture k ∧ ∀ slot, k.data slot = none := by
  obtain ⟨_, branch, fits⟩ := prepare_sound prepared b
  obtain ⟨ready, _, mid, ran, same, safe⟩ := compile_sound ok wf proj branch
  obtain ⟨k, exit, safe', cleared⟩ := tail_sound ready safe same fits emitted
  refine ⟨k, ?_, safe', cleared⟩
  rw [execute_append, ran]
  exact exit

end SHITalgebra.Owner.CommonExit
