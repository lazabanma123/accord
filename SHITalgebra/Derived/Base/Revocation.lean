import SHITalgebra.Core.Base.Composition

/-! 每次成功释放都撤销当时指向该槽的全部别名。若后续没有绑定到指定名字，
任意有限次槽位复用都不能让该名字重新可用。这里只处理 Model 的存活性。 -/
namespace SHITalgebra.Revocation

variable {a : Alias} {s : Slot} {src : Place} {t u : Table} {ops : List Op}

-- 只排除以 a 为目标的绑定。允许经任意路径创建、释放或绑定其他名字。
def Untouched (a : Alias) (ops : List Op) : Prop :=
  ∀ p, Op.use p (.bind a) ∉ ops

private theorem keep {op : Op} (off : t.refs a = none)
    (other : ∀ p, op ≠ .use p (.bind a)) (pass : t.step op = some u) :
    u.refs a = none := by
  cases op with
  | create s n =>
    simp only [Table.step] at pass
    split at pass
    · contradiction
    · cases pass; exact off
  | use p act =>
    obtain ⟨r,_,rest⟩ := Option.bind_eq_some_iff.mp pass
    split at rest
    · cases rest
      cases act with
      | bind b =>
        have ne : a ≠ b := by rintro rfl; exact other p rfl
        simp [Table.applyAt, put, ne, off]
      | read | write | free => simp [Table.applyAt, off]
    · contradiction

theorem stays_absent (off : t.refs a = none) (noBind : Untouched a ops)
    (pass : Fragment t ops u) : u.refs a = none := by
  induction ops generalizing t with
  | nil => cases pass; exact off
  | cons op rest ih =>
    obtain ⟨_,first,tail⟩ := Option.bind_eq_some_iff.mp pass
    have other : ∀ p, op ≠ .use p (.bind a) := by
      intro p eq
      exact noBind p (List.mem_cons.mpr (.inl eq.symm))
    exact ih (keep off other first) (fun p mem => noBind p (List.mem_cons_of_mem _ mem)) tail

theorem revoked (bound : t.refs a = some s) (target : t.lookup src = some s)
    (noBind : Untouched a ops) (pass : Fragment t (.use src .free :: ops) u) :
    u.refs a = none ∧ ∀ act, u.step (.use (.ref a) act) = none := by
  obtain ⟨v,first,tail⟩ := Option.bind_eq_some_iff.mp pass
  have absent : v.refs a = none := by
    cases live : t.live s <;> simp [Table.step,target,live] at first
    subst v
    simp [Table.applyAt,bound]
  have gone := stays_absent absent noBind tail
  exact ⟨gone,fun act => by simp [Table.step,Table.lookup,gone]⟩

-- 即使在释放和旧名访问之间插入不合法的片段，整段也不会被接受。
theorem reject (bound : t.refs a = some s) (target : t.lookup src = some s)
    (noBind : Untouched a ops) (act : Action) (tail : List Op) :
    execute Table.step t ((.use src .free :: ops) ++ .use (.ref a) act :: tail) = none := by
  rw [execute_append]
  cases ran : execute Table.step t (.use src .free :: ops) with
  | none => rfl
  | some v => simp [execute,(revoked bound target noBind ran).2 act]

theorem heap_reject {h : Heap} (ok : NoFuture h) (bound : h.lookup (.ref a) = some s)
    (target : h.lookup src = some s) (noBind : Untouched a ops) (act : Action) (tail : List Op) :
    execute Heap.step h ((.use src .free :: ops) ++ .use (.ref a) act :: tail) = none := by
  have lookup : (project h).lookup src = some s := by cases src <;> exact target
  have denied := reject (t := project h) (a := a) bound lookup noBind act tail
  rw [(simulation _ h ok).1] at denied
  exact Option.map_eq_none_iff.mp denied

-- 相同检查表决定同一后续指令串的接受性及出口投影，不要求两堆载荷相同。
theorem same_future {h k : Heap} (left : NoFuture h) (right : NoFuture k)
    (same : project h = project k) (code : List Op) :
    (execute Heap.step h code).map project = (execute Heap.step k code).map project := by
  rw [← (simulation code h left).1, ← (simulation code k right).1, same]

-- 成功绑定只要求来源当前可用，既不读取目标旧值，也不要求沿用旧槽。
theorem rebind (lookup : t.lookup src = some s) (live : t.live s = true) (a : Alias) :
    ∃ v, t.step (.use src (.bind a)) = some v ∧ v.refs a = some s ∧
      v.step (.use (.ref a) .read) = some v := by
  refine ⟨t.applyAt s (.bind a), ?_, ?_, ?_⟩
  · simp [Table.step,lookup,live]
  · simp [Table.applyAt,put]
  · simp [Table.step,Table.lookup,Table.applyAt,put,live]

end SHITalgebra.Revocation
