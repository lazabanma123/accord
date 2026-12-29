import SHITalgebra.Core.Owner.OwnerSoundness

/-! 正常退出。局部名已消除遮蔽。清理代码只依赖块尾的所有者环境，
不读取堆，也不需要记录创建或移动的历史。 -/
namespace SHITalgebra.Owner

-- 每发出一次 free 就撤销绑定，重复列出的名字也只会清理一次。
def cleanup (env : Env) : List Name → List Instr
  | [] => []
  | x :: xs =>
    match env x with
    | none => cleanup env xs
    | some _ => .free x :: cleanup (put env x none) xs

def localSlot (env : Env) (locals : List Name) (s : Slot) : Prop :=
  ∃ x ∈ locals, env x = some s

-- 所有比较都以清理前的状态为准，不能恢复块入口的旧值。
structure Exit (locals : List Name) (env : Env) (h : Heap) (next : Env) (last : Heap) : Prop where
  names : ∀ x, next x = if x ∈ locals then none else env x
  freed : ∀ s, localSlot env locals s → last.data s = none ∧ last.epoch s = h.epoch s + 1
  kept : ∀ s, ¬ localSlot env locals s → last.data s = h.data s ∧ last.epoch s = h.epoch s
  refs : last.refs = h.refs
  acc : last.acc = h.acc

variable {env next : Env} {h last : Heap} {x : Name} {xs : List Name} {s : Slot}

private theorem Exit.skip (rest : Exit xs env h next last) (absent : env x = none) :
    Exit (x :: xs) env h next last := by
  have same (r : Slot) : localSlot env (x :: xs) r ↔ localSlot env xs r := by
    simp [localSlot, absent]
  refine ⟨?_, fun r found => rest.freed r ((same r).mp found),
    fun r outside => rest.kept r (mt (same r).mpr outside), rest.refs, rest.acc⟩
  intro z
  rw [rest.names]
  by_cases eq : z = x <;> simp [eq, absent]

private theorem Exit.release {v : Nat} (ok : OwnOK env (project h)) (bound : env x = some s)
    (rest : Exit xs (put env x none) (h.applyAt s v .free) next last) :
    Exit (x :: xs) env h next last := by
  -- 唯一性保证剩余名字不会再指向刚释放的槽位。
  have once : ¬ localSlot (put env x none) xs s := by
    rintro ⟨z, _, hz⟩
    by_cases eq : z = x
    · simp [put, eq] at hz
    · exact eq (ok.unique (by simpa [put, eq] using hz) bound)
  refine ⟨?_, ?_, ?_, rest.refs, rest.acc⟩
  · intro z
    rw [rest.names]
    by_cases eq : z = x <;> simp [put, eq]
  · intro r found
    by_cases eq : r = s
    · subst r
      simpa [Heap.applyAt, put] using rest.kept s once
    · obtain ⟨z, mem, hz⟩ := found
      have ne : z ≠ x := by rintro rfl; simp [bound, Ne.symm eq] at hz
      have tail := rest.freed r ⟨z, (List.mem_cons.mp mem).resolve_left ne, by simp [put, ne, hz]⟩
      simpa [Heap.applyAt, put, eq] using tail
  · intro r outside
    have ne : r ≠ s := by rintro rfl; exact outside ⟨x, by simp, bound⟩
    have absent : ¬ localSlot (put env x none) xs r := by
      rintro ⟨z, mem, hz⟩
      by_cases eq : z = x
      · simp [put, eq] at hz
      · exact outside ⟨z, List.mem_cons_of_mem _ mem, by simpa [put, eq] using hz⟩
    simpa [Heap.applyAt, put, ne] using rest.kept r absent

-- 解析后的第一条 free 与后续清理共享更新过的名字表。
private theorem eval_free {α : Type} {step : α → Op → Option α} {a b : α}
    (bound : env x = some s) (freed : step a (.use (.slot s) .free) = some b)
    (tail : List Instr) :
    evalWith step env a (.free x :: tail) = evalWith step (put env x none) b tail := by
  simp [evalWith, lower, resolve, bound]
  cases lower (put env x none) tail with
  | none => rfl
  | some pair => cases pair; simp [execute, freed]

theorem cleanup_spec (locals : List Name) (wf : NoFuture h) (ok : OwnOK env (project h)) :
    ∃ e k, evalWith Table.step env (project h) (cleanup env locals) = some (e, project k) ∧
      evalWith Heap.step env h (cleanup env locals) = some (e, k) ∧
      Exit locals env h e k ∧ OwnOK e (project k) ∧ NoFuture k := by
  induction locals generalizing env h with
  | nil =>
    exact ⟨env, h, rfl, rfl, ⟨by simp, by simp [localSlot], by simp, rfl, rfl⟩, ok, wf⟩
  | cons x xs ih =>
    cases bound : env x with
    | none =>
      obtain ⟨e, k, typed, ran, spec, owns, safe⟩ := ih wf ok
      rw [cleanup, bound]
      exact ⟨e, k, typed, ran, spec.skip bound, owns, safe⟩
    | some s =>
      have live := (ok.cover s).mpr ⟨x, bound⟩
      obtain ⟨v, val⟩ := Option.isSome_iff_exists.mp live
      let mid := h.applyAt s v .free
      have freeH : h.step (.use (.slot s) .free) = some mid := by
        simp [Heap.step, Heap.lookup, val, mid]
      have freeT : (project h).step (.use (.slot s) .free) = some (project mid) := by
        rw [(step_correct h wf _).1, freeH]; rfl
      have midOK : OwnOK (put env x none) (project mid) :=
        resolve_preserves (i := .free x) (ops := [.use (.slot s) .free]) ok
          (by simp [resolve, bound]) (by simp [execute, freeT])
      obtain ⟨e, k, typed, ran, spec, owns, safe⟩ := ih (noFuture_apply h wf s v .free) midOK
      rw [cleanup, bound]
      exact ⟨e, k, (eval_free bound freeT _).trans typed, (eval_free bound freeH _).trans ran,
        spec.release ok bound, owns, safe⟩

-- 从块体的出口环境生成清理代码。槽位占用仍由原有检查器检验。
def withCleanup (env : Env) (body : List Instr) (locals : List Name) : Option (List Instr) := do
  let (mid, _) ← lower env body
  return body ++ cleanup mid locals

theorem lower_append (env : Env) (a b : List Instr) :
    lower env (a ++ b) = (do
      let (mid, head) ← lower env a
      let (final, tail) ← lower mid b
      return (final, head ++ tail)) := by
  induction a generalizing env with
  | nil => simp [lower]; cases lower env b <;> rfl
  | cons i rest ih =>
    simp only [List.cons_append, lower]
    cases resolve env i with
    | none => rfl
    | some pair =>
      obtain ⟨mid, ops⟩ := pair
      simp [ih, Option.bind_assoc, List.append_assoc]

theorem eval_append {α : Type} (step : α → Op → Option α) (env : Env) (state : α)
    (a b : List Instr) :
    evalWith step env state (a ++ b) = (evalWith step env state a).bind fun (mid, u) =>
      evalWith step mid u b := by
  unfold evalWith
  rw [lower_append]
  cases lower env a with
  | none => rfl
  | some pair =>
    obtain ⟨mid, head⟩ := pair
    simp
    cases st : execute step state head <;> cases lo : lower mid b <;>
      simp [execute_append, st, lo]

-- 任意已通过检查的直线块都能追加清理。结论描述真正拼接后的程序。
theorem scope_sound {body : List Instr} {mid : Env} {t : Table} (locals : List Name)
    (wf : NoFuture h) (ok : OwnOK env (project h))
    (accepted : evalWith Table.step env (project h) body = some (mid, t)) :
    ∃ code before e k, withCleanup env body locals = some code ∧
      evalWith Heap.step env h body = some (mid, before) ∧
      evalWith Table.step env (project h) code = some (e, project k) ∧
      evalWith Heap.step env h code = some (e, k) ∧
      Exit locals mid before e k ∧ OwnOK e (project k) ∧ NoFuture k := by
  obtain ⟨owns, before, ran, proj, safe⟩ := sound wf ok accepted
  subst t
  obtain ⟨e, k, typed, done, spec, finalOK, finalSafe⟩ := cleanup_spec locals safe owns
  refine ⟨body ++ cleanup mid locals, before, e, k, ?_, ran, ?_, ?_, spec, finalOK, finalSafe⟩
  · unfold evalWith at accepted
    obtain ⟨⟨m, ops⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [withCleanup, lo]
  · rw [eval_append, accepted]; exact typed
  · rw [eval_append, ran]; exact done

-- 若块尾所有仍持有资源的名字都在清理范围内，出口就没有活槽。
theorem Exit.empty (spec : Exit xs env h next last) (ok : OwnOK next (project last))
    (all : ∀ x r, env x = some r → x ∈ xs) : ∀ r, last.data r = none := by
  intro r
  cases occupied : last.data r
  · rfl
  obtain ⟨z, hz⟩ := (ok.cover r).mp (by simp [project, occupied])
  rw [spec.names] at hz
  split at hz
  · contradiction
  · exact (‹z ∉ xs› (all z r hz)).elim

end SHITalgebra.Owner
