import SHITalgebra.Core.Owner.Binding

/-! 有限地检查两个正常出口。只在已通过槽位检查后比较绑定。
所有者指令可以撤销已有别名，但不能创建底层别名。 -/
namespace SHITalgebra.Owner

def touched : Instr → List Name
  | .create x _ _ | .free x => [x]
  | .move x y => [x, y]
  | .read _ | .write _ _ => []

-- 清理后已恢复入口绑定的名字无需参与两臂比较。
def delta (start finish : Env) (code : List Instr) : List Name :=
  (code.flatMap touched).filter fun x => start x != finish x

variable {env out : Env} {t u : Table} {code : List Instr} {x : Name}

private theorem step_effect {i : Instr} {ops : List Op}
    (lo : resolve env i = some (out, ops)) (ran : Fragment t ops u) :
    (∀ z, z ∉ touched i → out z = env z) ∧
    (∀ p, t.refs p = none → u.refs p = none) := by
  unfold Fragment at ran
  cases i with
  | create z r n =>
    simp [resolve] at lo
    obtain ⟨_, rfl, rfl⟩ := lo
    cases live : t.live r <;> simp [execute, Table.step, live] at ran
    subst u
    refine ⟨fun y ne => ?_, fun _ h => h⟩
    simp [touched] at ne
    simp [put, ne]
  | move z y =>
    cases hz : env z <;> cases hy : env y <;> simp [resolve, hz, hy] at lo
    obtain ⟨rfl, rfl⟩ := lo
    cases ran
    refine ⟨fun w ne => ?_, fun _ h => h⟩
    simp [touched] at ne
    simp [transfer, swap, ne]
  | read z | write z _ | free z =>
    cases hz : env z with
    | none => simp [resolve, hz] at lo
    | some r =>
      simp [resolve, hz] at lo
      obtain ⟨rfl, rfl⟩ := lo
      cases live : t.live r <;> simp [execute, Table.step, Table.lookup, live] at ran
      subst u
      constructor
      · intro y ne
        simp [touched] at ne
        simp [put, ne]
      · intro p absent
        simp [Table.applyAt, absent]

theorem frame_effect (ran : evalWith Table.step env t code = some (out, u)) :
    (∀ z, z ∉ code.flatMap touched → out z = env z) ∧
    (∀ p, t.refs p = none → u.refs p = none) := by
  induction code generalizing env t with
  | nil =>
    cases ran
    exact ⟨fun _ _ => rfl, fun _ h => h⟩
  | cons i rest ih =>
    rw [← List.singleton_append, eval_append] at ran
    obtain ⟨⟨mid, v⟩, first, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨later, refs⟩ := ih tail
    cases hi : resolve env i with
    | none => simp [evalWith, lower, hi] at first
    | some pair =>
      obtain ⟨m, ops⟩ := pair
      simp [evalWith, lower, hi] at first
      obtain ⟨_, done, eq⟩ := Option.bind_eq_some_iff.mp first
      cases eq
      obtain ⟨now, initial⟩ := step_effect hi done
      refine ⟨fun z fresh => ?_, fun p absent => refs p (initial p absent)⟩
      simp only [List.flatMap_cons, List.mem_append, not_or] at fresh
      exact (later z fresh.2).trans (now z fresh.1)

theorem mem_delta (ran : evalWith Table.step env t code = some (out, u)) :
    x ∈ delta env out code ↔ env x ≠ out x := by
  simp only [delta, List.mem_filter, bne_iff_ne]
  refine ⟨And.right, fun ne => ⟨?_, ne⟩⟩
  by_cases mem : x ∈ code.flatMap touched
  · exact mem
  · exact (ne ((frame_effect ran).1 x mem).symm).elim

-- aliases 是入口可能存在的别名编号的有限上界。纯所有者入口取空列表。
structure Frame (aliases : List Alias) where
  env : Env
  table : Table
  owns : OwnOK env table
  covers : ∀ p, p ∉ aliases → table.refs p = none

namespace Frame

def start : Frame [] := ⟨empty, {}, empty_ok, fun _ _ => rfl⟩

variable {aliases : List Alias} {f g : Frame aliases}

private def checked (ran : evalWith Table.step f.env f.table code = some (out, u)) :
    Frame aliases := by
  exact ⟨out, u, f.owns.after_eval ran, fun p absent => (frame_effect ran).2 p (f.covers p absent)⟩

def advance (f : Frame aliases) (body : List Instr) : Option (Frame aliases) :=
  match ran : evalWith Table.step f.env f.table body with
  | none => none
  | some (_, _) => some (checked ran)

theorem advance_iff : f.advance code = some g ↔
    evalWith Table.step f.env f.table code = some (g.env, g.table) := by
  unfold advance
  split <;> rename_i ran
  · simp [ran]
  · cases g; simp [ran, checked]

-- OwnOK 使存活表由环境唯一确定。别名必须另比，因为释放后重建会撤销旧别名。
theorem same_frame (names : f.env = g.env)
    (refs : ∀ p ∈ aliases, f.table.refs p = g.table.refs p) : f = g := by
  have live := f.owns.same_live (names.symm ▸ g.owns : OwnOK f.env g.table)
  have allRefs : f.table.refs = g.table.refs := by
    funext p
    by_cases mem : p ∈ aliases
    · exact refs p mem
    · rw [f.covers p mem, g.covers p mem]
  have tables : f.table = g.table := by
    change Table.mk f.table.live f.table.refs = Table.mk g.table.live g.table.refs
    exact (Table.mk.injEq ..).mpr ⟨live, allRefs⟩
  exact (Frame.mk.injEq ..).mpr ⟨names, tables⟩

theorem advance_of_eval {e : Env} {t : Table}
    (typed : evalWith Table.step f.env f.table code = some (e,t)) :
    ∃ k, f.advance code = some k ∧ k.env = e ∧ k.table = t := by
  unfold advance
  split
  · rename_i bad
    simp [typed] at bad
  · rename_i eq
    rw [typed] at eq
    cases eq
    exact ⟨_,rfl,rfl,rfl⟩

-- 空入口没有外部别名。成功执行后若没有所有者，存活表也必为空。
theorem start_iff :
    start.advance code = some start ↔ ∃ h, run code = some (empty,h) := by
  have wf : NoFuture {} := by intro a r g found; cases found
  constructor
  · intro ok
    obtain ⟨_,h,ran,_⟩ := Owner.sound wf empty_ok (advance_iff.mp ok)
    exact ⟨h,ran⟩
  · rintro ⟨h,ran⟩
    obtain ⟨k,adv,env,_⟩ := advance_of_eval (f := start) (eval_project wf ran)
    exact (same_frame (g := start) env (by simp) : k = start) ▸ adv

private def agree (base : Env) (left right : List Instr) (l r : Frame aliases) : Bool :=
  let names := (delta base l.env left ++ delta base r.env right).eraseDups
  names.all (fun z => l.env z == r.env z) &&
    aliases.all (fun p => l.table.refs p == r.table.refs p)

private theorem agree_iff {l r : Frame aliases} {left right : List Instr}
    (hl : f.advance left = some l) (hr : f.advance right = some r) :
    agree f.env left right l r = true ↔ l = r := by
  simp only [agree, Bool.and_eq_true, List.all_eq_true, List.mem_eraseDups, beq_iff_eq]
  constructor
  · rintro ⟨names, refs⟩
    refine same_frame (funext fun z => ?_) refs
    by_cases a : f.env z = l.env z
    · by_cases b : f.env z = r.env z
      · exact a.symm.trans b
      · exact names z (List.mem_append.mpr (.inr ((mem_delta (advance_iff.mp hr)).mpr b)))
    · exact names z (List.mem_append.mpr (.inl ((mem_delta (advance_iff.mp hl)).mpr a)))
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def join? (f : Frame aliases) (arms : Bool → Option (List Instr)) : Option (Frame aliases) := do
  let left ← arms true
  let right ← arms false
  let l ← f.advance left
  let r ← f.advance right
  if agree f.env left right l r then some l else none

-- 返回公共出口，供下一段继续检查。两臂都必须成功生成并通过检查。
theorem join_iff {arms : Bool → Option (List Instr)} :
    f.join? arms = some g ↔ Joins f.env f.table arms g.env g.table := by
  constructor
  · intro success
    unfold join? at success
    obtain ⟨left, a, rest⟩ := Option.bind_eq_some_iff.mp success
    obtain ⟨right, b, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨l, hl, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨r, hr, done⟩ := Option.bind_eq_some_iff.mp rest
    simp [agree_iff hl hr] at done
    obtain ⟨rfl, rfl⟩ := done
    intro cond
    cases cond
    · exact Option.bind_eq_some_iff.mpr ⟨right, b, advance_iff.mp hr⟩
    · exact Option.bind_eq_some_iff.mpr ⟨left, a, advance_iff.mp hl⟩
  · intro joined
    obtain ⟨left, a, first⟩ := Option.bind_eq_some_iff.mp (joined true)
    obtain ⟨right, b, second⟩ := Option.bind_eq_some_iff.mp (joined false)
    have hl := advance_iff.mpr first
    have hr := advance_iff.mpr second
    simp [join?, a, b, hl, hr, (agree_iff hl hr).mpr rfl]

theorem accepts_iff {arms : Bool → Option (List Instr)} :
    (f.join? arms).isSome = true ↔ ∃ e v, Joins f.env f.table arms e v := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨g, ok⟩
    exact ⟨_, _, join_iff.mp ok⟩
  · rintro ⟨e, v, joined⟩
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp (joined true)
    exact ⟨checked ran, join_iff.mpr joined⟩

-- 检查一次公共后缀，对任一实际选中的分支都得到相同的出口投影。
theorem join_then_sound {arms : Bool → Option (List Instr)} {tail : List Instr} {h : Heap}
    (wf : NoFuture h) (entry : project h = f.table)
    (accepted : (f.join? arms).bind (fun mid => mid.advance tail) = some g) (b : Bool) :
    ∃ branch k, arms b = some branch ∧
      evalWith Heap.step f.env h (branch ++ tail) = some (g.env, k) ∧
      project k = g.table ∧ NoFuture k := by
  obtain ⟨_, joined, after⟩ := Option.bind_eq_some_iff.mp accepted
  have ok : OwnOK f.env (project h) := entry.symm ▸ f.owns
  have both := join_iff.mp joined
  rw [← entry] at both
  obtain ⟨branch, k, gen, ran, proj, _, safe⟩ :=
    join_sound wf ok both (advance_iff.mp after) b
  exact ⟨branch, k, gen, ran, proj, safe⟩

end Frame
end SHITalgebra.Owner
