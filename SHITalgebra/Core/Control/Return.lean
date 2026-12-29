import SHITalgebra.Core.Control.Scope

/-! 返回值交接。每一层只用 move 和现有的局部清理，比较 lower 实际产生的
出口环境和有序指令。各层名字已经消除遮蔽，列表从内向外排列。 -/
namespace SHITalgebra.Owner.Return

-- 最后一层交给调用者。中间层可以先交给上一层的临时名。
def stage (env : Env) (src dst : Name) (locals : List Name) : Option (Env × List Op) :=
  if dst ∈ locals then none
  else lower env (.move src dst :: cleanup (transfer env src dst) locals)

structure Hop where
  locals : List Name
  tmp : Name

def via (env : Env) (src ret : Name) (outer : List Name) :
    List Hop → Option (Env × List Op)
  | [] => stage env src ret outer
  | hop :: rest => do
    let (mid, first) ← stage env src hop.tmp hop.locals
    let (last, tail) ← via mid hop.tmp ret outer rest
    return (last, first ++ tail)

def localsOf (outer : List Name) : List Hop → List Name
  | [] => outer
  | hop :: rest => hop.locals ++ localsOf outer rest

-- 证明用的清理摘要。基准环境已去掉返回值，故释放序列与交接目标无关。
private def drain (env : Env) : List Name → Env × List Op
  | [] => (env, [])
  | x :: xs =>
    match env x with
    | none => drain env xs
    | some s =>
      let (last, ops) := drain (put env x none) xs
      (last, .use (.slot s) .free :: ops)

private theorem drain_names (env : Env) (xs : List Name) (x : Name) :
    (drain env xs).1 x = if x ∈ xs then none else env x := by
  induction xs generalizing env x with
  | nil => simp [drain]
  | cons y ys ih =>
    cases found : env y <;> by_cases eq : x = y <;>
      simp [drain, found, ih, put, eq]

private theorem drain_append (env : Env) (xs ys : List Name) :
    drain env (xs ++ ys) =
      let (mid, first) := drain env xs
      let (last, tail) := drain mid ys
      (last, first ++ tail) := by
  induction xs generalizing env with
  | nil => simp [drain]
  | cons x xs ih => cases found : env x <;> simp [drain, found, ih]

private theorem lower_cleanup (env : Env) (xs : List Name) (dst : Name) (s : Slot)
    (outside : dst ∉ xs) :
    let moved := put env dst (some s)
    lower moved (cleanup moved xs) =
      some (put (drain env xs).1 dst (some s), (drain env xs).2) := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at outside
    obtain ⟨ne, rest⟩ := outside
    have atX : put env dst (some s) x = env x := by simp [put, Ne.symm ne]
    have commute : put (put env dst (some s)) x none = put (put env x none) dst (some s) := by
      funext z
      by_cases eq : z = x <;> simp [put, eq, Ne.symm ne]
    cases found : env x <;>
      simp [cleanup, drain, atX, found, lower, resolve, commute, ih _ rest]

variable {env : Env} {src tmp ret : Name} {s : Slot} {inner outer : List Name}

private theorem stage_eq (bound : env src = some s) (fresh : env ret = none)
    (outside : ret ∉ outer) :
    stage env src ret outer =
      let (e, ops) := drain (put env src none) outer
      some (put e ret (some s), ops) := by
  have ne : ret ≠ src := by rintro rfl; simp [bound] at fresh
  have move : transfer env src ret = put (put env src none) ret (some s) := by
    funext z
    by_cases h : z = src <;> by_cases k : z = ret <;>
      simp_all [transfer, swap, put]
  simp [stage, outside, lower, resolve, bound, fresh, move, lower_cleanup _ _ _ _ outside]

-- 折叠两个相邻作用域。tmp 可以列在外层清理表中，交接后它已经为空。
theorem two_scopes (bound : env src = some s) (vacant : env tmp = none)
    (fresh : env ret = none) (different : tmp ≠ ret) (escapes : tmp ∉ inner)
    (outside : ret ∉ inner ++ outer) :
    via env src ret outer [⟨inner, tmp⟩] = stage env src ret (inner ++ outer) := by
  let mid := (drain (put env src none) inner).1
  have vacant' (x : Name) (hx : env x = none) : mid x = none := by
    simp [mid, drain_names, put, hx]
  have atTmp : put mid tmp (some s) tmp = some s := by simp [put]
  have atRet : put mid tmp (some s) ret = none := by
    simp [put, Ne.symm different, vacant' ret fresh]
  have back : put (put mid tmp (some s)) tmp none = mid := by
    funext z
    by_cases eq : z = tmp <;> simp [put, eq, vacant' tmp vacant]
  have last := stage_eq atTmp atRet (fun h => outside (List.mem_append_right _ h) : ret ∉ outer)
  rw [back] at last
  unfold mid at last
  simp [via, stage_eq bound vacant escapes, stage_eq bound fresh outside, drain_append, last]

-- 只检查初始名字和各层的静态清理范围，无需预设任一中间环境的结果。
theorem collapse {hops : List Hop} (bound : env src = some s) (fresh : env ret = none)
    (outside : ret ∉ localsOf outer hops) (distinct : (hops.map Hop.tmp).Nodup)
    (temps : ∀ h ∈ hops, env h.tmp = none ∧ h.tmp ≠ ret ∧ h.tmp ∉ h.locals) :
    via env src ret outer hops = stage env src ret (localsOf outer hops) := by
  induction hops generalizing env src with
  | nil => rfl
  | cons h rest ih =>
    obtain ⟨vacant, ne, escapes⟩ := temps h (by simp)
    obtain ⟨unused, unique⟩ := List.nodup_cons.mp distinct
    let mid := put (drain (put env src none) h.locals).1 h.tmp (some s)
    have emptyAt (x : Name) (hx : env x = none) (diff : h.tmp ≠ x) : mid x = none := by
      simp [mid, put, Ne.symm diff, drain_names, hx]
    have more : ∀ k ∈ rest, mid k.tmp = none ∧ k.tmp ≠ ret ∧ k.tmp ∉ k.locals := by
      intro k mem
      obtain ⟨vac, diff, out⟩ := temps k (List.mem_cons_of_mem _ mem)
      exact ⟨emptyAt _ vac (fun eq => unused (List.mem_map.mpr ⟨k, mem, eq.symm⟩)), diff, out⟩
    have tail := ih (src := h.tmp) (by simp [mid, put]) (emptyAt ret fresh ne)
      (fun mem => outside (List.mem_append_right h.locals mem)) unique more
    change _ = stage env src ret (h.locals ++ localsOf outer rest)
    rw [← two_scopes bound vacant fresh ne escapes outside]
    unfold mid at tail
    simp [via, stage_eq bound vacant escapes, tail]

-- 防止两边同时失败造成空洞的等价。合法入口一定能把同一实例交给调用者。
theorem stage_sound {h : Heap} (wf : NoFuture h) (ok : OwnOK env (project h))
    (bound : env src = some s) (fresh : env ret = none) (outside : ret ∉ outer) :
    ∃ e ops k, stage env src ret outer = some (e, ops) ∧
      execute Table.step (project h) ops = some (project k) ∧ execute Heap.step h ops = some k ∧
      e ret = some s ∧ e src = none ∧ k.data s = h.data s ∧ k.epoch s = h.epoch s ∧
      Exit outer (transfer env src ret) h e k ∧ OwnOK e (project k) ∧ NoFuture k := by
  obtain ⟨move, movedOK, old, new, _⟩ := move_spec ok bound fresh
  obtain ⟨e, k, typed, ran, spec, owns, safe⟩ := cleanup_spec outer wf movedOK
  have keep : ¬ localSlot (transfer env src ret) outer s := by
    rintro ⟨z, mem, hz⟩
    exact outside (movedOK.unique hz new ▸ mem)
  obtain ⟨data, epoch⟩ := spec.kept s keep
  unfold evalWith at typed ran
  obtain ⟨⟨_, ops⟩, lo, done⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_, checked, eq⟩ := Option.bind_eq_some_iff.mp done
  cases eq
  refine ⟨e, ops, k, by simp [stage, outside, lower, move, lo], checked, ?_,
    by rw [spec.names, ite_eq_right outside, new], by simp [spec.names, old],
    data, epoch, spec, owns, safe⟩
  cases run : execute Heap.step h ops <;> simp [lo, run] at ran
  exact congrArg some ran

end SHITalgebra.Owner.Return
