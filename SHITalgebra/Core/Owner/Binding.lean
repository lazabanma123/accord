import SHITalgebra.Core.Control.Scope

/-! 已解析名字的直线块。只有带初值的 create 和 move 的目标引入所有者。
块表达式把结果移给外层的新名字，交接点不属于块体的局部绑定。 -/
namespace SHITalgebra.Owner

def bindings (body : List Instr) : List Name :=
  body.filterMap fun
    | .create x _ _ | .move _ x => some x
    | .read _ | .write _ _ | .free _ => none

def block (env : Env) (body : List Instr) : Option (List Instr) :=
  withCleanup env body (bindings body)

def yieldTo (env : Env) (body : List Instr) (src dst : Name) : Option (List Instr) :=
  if env dst = none ∧ dst ∉ bindings body then
    withCleanup env (body ++ [.move src dst]) (bindings body)
  else none

variable {env mid next : Env} {body : List Instr} {x : Name} {s : Slot} {h : Heap} {t : Table}

-- 任何已通过检查的程序，在每个指令边界都只能经有效名字读到有初值的槽。
theorem initialized_at {tail : List Instr} (wf : NoFuture h) (ok : OwnOK env (project h))
    (accepted : evalWith Table.step env (project h) (body ++ tail) = some (next, t)) :
    ∃ e k, evalWith Heap.step env h body = some (e, k) ∧
      ∀ z r, e z = some r → ∃ n, k.data r = some n := by
  rw [eval_append] at accepted
  obtain ⟨⟨e, u⟩, first, _⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨owns, k, ran, proj, _⟩ := sound wf ok first
  subst u
  exact ⟨e, k, ran, fun z r bound => Option.isSome_iff_exists.mp
    ((owns.cover r).mpr ⟨z, bound⟩)⟩

private theorem step_origin {i : Instr} {ops : List Op}
    (step : resolve env i = some (mid, ops)) (bound : mid x = some s) :
    x ∈ bindings [i] ∨ env x = some s := by
  cases i with
  | create z r n =>
    simp [resolve] at step
    obtain ⟨_, rfl, rfl⟩ := step
    by_cases eq : x = z
    · simp [bindings, eq]
    · exact .inr (by simpa [put, eq] using bound)
  | move z y =>
    cases hz : env z <;> cases hy : env y <;> simp [resolve, hz, hy] at step
    obtain ⟨rfl, rfl⟩ := step
    by_cases eq : x = y
    · simp [bindings, eq]
    · by_cases src : x = z
      · simp [transfer, swap, src, hy] at bound
      · exact .inr (by simpa [transfer, swap, eq, src] using bound)
  | free z =>
    cases hz : env z <;> simp [resolve, hz] at step
    obtain ⟨rfl, rfl⟩ := step
    right
    by_cases eq : x = z <;> simp [put, eq] at bound
    exact bound
  | read z | write z _ =>
    cases hz : env z <;> simp [resolve, hz] at step
    obtain ⟨rfl, rfl⟩ := step
    exact .inr bound

-- 未被本块引入的出口绑定只能原样来自入口。
theorem binding_origin {ops : List Op} (lo : lower env body = some (mid, ops))
    (bound : mid x = some s) : x ∈ bindings body ∨ env x = some s := by
  induction body generalizing env ops with
  | nil => cases lo; exact .inr bound
  | cons i rest ih =>
    rw [lower] at lo
    obtain ⟨⟨e, head⟩, step, tail⟩ := Option.bind_eq_some_iff.mp lo
    obtain ⟨⟨u, code⟩, later, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    have split : bindings (i :: rest) = bindings [i] ++ bindings rest := by
      simp only [bindings, ← List.filterMap_append, List.singleton_append]
    rw [split, List.mem_append]
    rcases ih later with mem | prior
    · exact .inl (.inr mem)
    · exact (step_origin step prior).imp_left Or.inl

private theorem input_binding (accepted : evalWith Table.step env (project h) body = some (mid, t))
    (outside : x ∉ bindings body) (bound : mid x = some s) : env x = some s := by
  unfold evalWith at accepted
  obtain ⟨⟨m, ops⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact (binding_origin lo bound).resolve_left outside

theorem block_sound (wf : NoFuture h) (ok : OwnOK env (project h))
    (accepted : evalWith Table.step env (project h) body = some (mid, t)) :
    ∃ code e k, block env body = some code ∧
      evalWith Table.step env (project h) code = some (e, project k) ∧
      evalWith Heap.step env h code = some (e, k) ∧
      (∀ z r, e z = some r → env z = some r) ∧ OwnOK e (project k) ∧ NoFuture k := by
  obtain ⟨code, _, e, k, gen, _, typed, ran, spec, owns, safe⟩ :=
    scope_sound (bindings body) wf ok accepted
  refine ⟨code, e, k, gen, typed, ran, ?_, owns, safe⟩
  intro z r bound
  rw [spec.names] at bound
  split at bound
  · contradiction
  exact input_binding accepted ‹z ∉ bindings body› bound

theorem block_closed (accepted : check body = true) :
    ∃ code k, block empty body = some code ∧ check code = true ∧
      run code = some (empty, k) ∧ ∀ r, k.data r = none := by
  obtain ⟨⟨m, u⟩, typed⟩ := Option.isSome_iff_exists.mp accepted
  obtain ⟨code, e, k, gen, passed, ran, origin, owns, _⟩ :=
    block_sound (h := {}) (by intro a r g found; cases found) empty_ok typed
  have eq : e = empty := by
    funext z
    cases he : e z with
    | none => rfl
    | some r => cases origin z r he
  subst e
  refine ⟨code, k, gen, Option.isSome_iff_exists.mpr ⟨_, passed⟩, ran, ?_⟩
  intro r
  simpa [project, empty] using owns.cover r

-- 外层的结果名在块体求值完成后才获得绑定。唯一性排除清理时误释放该槽。
theorem yield_sound {src dst : Name} (wf : NoFuture h) (ok : OwnOK env (project h))
    (accepted : evalWith Table.step env (project h) body = some (mid, t))
    (bound : mid src = some s) (fresh : env dst = none) (outside : dst ∉ bindings body) :
    ∃ code before e k, yieldTo env body src dst = some code ∧
      evalWith Heap.step env h body = some (mid, before) ∧
      evalWith Table.step env (project h) code = some (e, project k) ∧
      evalWith Heap.step env h code = some (e, k) ∧
      e dst = some s ∧ e src = none ∧ k.data s = before.data s ∧ k.epoch s = before.epoch s ∧
      (∀ z r, e z = some r → z = dst ∨ env z = some r) ∧ OwnOK e (project k) ∧ NoFuture k := by
  have vacant : mid dst = none := by
    cases found : mid dst with
    | none => rfl
    | some r => exact absurd (input_binding accepted outside found) (by simp [fresh])
  obtain ⟨midOK, last, bodyRan, _, _⟩ := sound wf ok accepted
  obtain ⟨_, movedOK, old, new, other⟩ := move_spec midOK bound vacant
  have moved : evalWith Table.step env (project h) (body ++ [.move src dst]) =
      some (transfer mid src dst, t) := by
    rw [eval_append, accepted]
    exact move_unchanged _ _ bound vacant
  obtain ⟨code, before, e, k, gen, ran, typed, done, spec, owns, safe⟩ :=
    scope_sound (bindings body) wf ok moved
  have keep : ¬ localSlot (transfer mid src dst) (bindings body) s := by
    rintro ⟨z, mem, hz⟩
    exact outside (movedOK.unique hz new ▸ mem)
  obtain ⟨data, epoch⟩ := spec.kept s keep
  refine ⟨code, before, e, k, by simp [yieldTo, fresh, outside, gen], ?_, typed, done,
    by rw [spec.names, ite_eq_right outside, new], by simp [spec.names, old], data, epoch, ?_, owns, safe⟩
  · rw [eval_append, bodyRan] at ran
    have eq := (move_unchanged Heap.step last bound vacant).symm.trans ran
    cases eq
    exact bodyRan
  · intro z r hz
    by_cases zd : z = dst
    · exact .inl zd
    rw [spec.names] at hz
    split at hz
    · contradiction
    by_cases zs : z = src
    · simp [zs, old] at hz
    rw [other z zs zd] at hz
    exact .inr (input_binding accepted ‹z ∉ bindings body› hz)

-- 两个正常出口必须给出同一环境和检查表，实际堆可以不同。
def Joins (env : Env) (t : Table) (arms : Bool → Option (List Instr)) (out : Env) (u : Table) :
    Prop := ∀ b, (arms b).bind (evalWith Table.step env t) = some (out, u)

theorem join_sound {arms : Bool → Option (List Instr)} {u : Table} {tail : List Instr}
    (wf : NoFuture h) (ok : OwnOK env (project h))
    (joined : Joins env (project h) arms mid t)
    (after : evalWith Table.step mid t tail = some (next, u)) (b : Bool) :
    ∃ code k, arms b = some code ∧ evalWith Heap.step env h (code ++ tail) = some (next, k) ∧
      project k = u ∧ OwnOK next u ∧ NoFuture k := by
  obtain ⟨code, gen, typed⟩ := Option.bind_eq_some_iff.mp (joined b)
  have full : evalWith Table.step env (project h) (code ++ tail) = some (next, u) := by
    rw [eval_append, typed]
    exact after
  obtain ⟨owns, k, ran, proj, safe⟩ := sound wf ok full
  exact ⟨code, k, gen, ran, proj, owns, safe⟩

end SHITalgebra.Owner
