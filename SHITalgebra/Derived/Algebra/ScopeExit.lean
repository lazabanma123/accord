import SHITalgebra.Core.Control.Target
import SHITalgebra.Core.Owner.Preserves

/-! 整槽退出。名字已消除遮蔽，比较的是清理后环境和堆，不包含分配器依赖。 -/
namespace SHITalgebra.Owner.ScopeExit

def close (xs : List Name) : Contract.Step (Env × Heap) :=
  fun (e,h) => evalWith Heap.step e h (cleanup e xs)

def hide (xs : List Name) (e : Env) : Env :=
  fun x => if x ∈ xs then none else e x

theorem cleanup_append (xs ys : List Name) (e : Env) :
    cleanup e (xs ++ ys) = cleanup e xs ++ cleanup (hide xs e) ys := by
  induction xs generalizing e with
  | nil =>
    have no : hide [] e = e := by funext x; simp [hide]
    simp [cleanup,no]
  | cons x xs ih =>
    cases bound : e x with
    | none =>
      have same : hide (x::xs) e = hide xs e := by
        funext n
        by_cases h : n = x <;> simp [hide,h,bound]
      simp [cleanup,bound,ih,same]
    | some s =>
      have same : hide (x::xs) e = hide xs (put e x none) := by
        funext n
        by_cases h : n = x <;> simp [hide,h,put]
      simp [cleanup,bound,ih,same]

variable {e : Env} {h : Heap}
theorem chain (xs ys : List Name) (wf : NoFuture h) (ok : OwnOK e (project h)) :
    Contract.seq (close xs) (close ys) (e,h) = close (xs ++ ys) (e,h) := by
  obtain ⟨f,k,_,ran,out,_⟩ := cleanup_spec xs wf ok
  have same : f = hide xs e := funext out.names
  simp only [Contract.seq,close,cleanup_append,eval_append,ran,Option.bind_some,same]

-- 这条等式不比较释放指令的顺序。
theorem extensional {xs ys : List Name} (eq : ∀ n, n ∈ xs ↔ n ∈ ys)
    (wf : NoFuture h) (ok : OwnOK e (project h)) :
    close xs (e,h) = close ys (e,h) := by
  obtain ⟨f,k,_,first,a,_⟩ := cleanup_spec xs wf ok
  obtain ⟨g,l,_,last,b,_⟩ := cleanup_spec ys wf ok
  have fg : f = g := by funext n; simp only [a.names,b.names,eq]
  have both : ∀ s, k.data s = l.data s ∧ k.epoch s = l.epoch s := by
    intro s
    have iff : localSlot e xs s ↔ localSlot e ys s := by simp only [localSlot,eq]
    by_cases x : localSlot e xs s
    · exact ⟨(a.freed s x).1.trans (b.freed s (iff.mp x)).1.symm,
        (a.freed s x).2.trans (b.freed s (iff.mp x)).2.symm⟩
    · exact ⟨(a.kept s x).1.trans (b.kept s (mt iff.mpr x)).1.symm,
        (a.kept s x).2.trans (b.kept s (mt iff.mpr x)).2.symm⟩
  have dat := funext fun s => (both s).1
  have epoch := funext fun s => (both s).2
  have refs := a.refs.trans b.refs.symm
  have acc := a.acc.trans b.acc.symm
  have kl : k = l := by
    cases k; cases l
    simp_all only
  simp only [close,first,last,fg,kl]

theorem idem (xs : List Name) (wf : NoFuture h) (ok : OwnOK e (project h)) :
    Contract.seq (close xs) (close xs) (e,h) = close xs (e,h) := by
  rw [chain xs xs wf ok]
  exact extensional (by simp) wf ok

theorem commute (xs ys : List Name) (wf : NoFuture h) (ok : OwnOK e (project h)) :
    Contract.seq (close xs) (close ys) (e,h) =
    Contract.seq (close ys) (close xs) (e,h) := by
  rw [chain xs ys wf ok,chain ys xs wf ok]
  exact extensional (by simp [or_comm]) wf ok

theorem empty_exit (s : Env × Heap) : close [] s = some s := rfl

def perform (code : List Instr) : Contract.Step (Env × Heap) :=
  fun (e,h) => evalWith Heap.step e h code

def scope (xs : List Name) (p : Contract.Step (Env × Heap)) := Contract.seq p (close xs)

theorem wp_scope (xs : List Name) (p : Contract.Step (Env × Heap)) (Q : Env × Heap → Prop) :
    Contract.wp (scope xs p) Q = Contract.wp p (Contract.wp (close xs) Q) :=
  Contract.wp_seq _ _ _

def Clean (xs : List Name) (e : Env) := ∀ x ∈ xs, e x = none
variable {xs : List Name}

theorem blank (c : Clean xs e) : close xs (e,h) = some (e,h) := by
  have empty : cleanup e xs = [] := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      have gone := c a List.mem_cons_self
      rw [cleanup,gone]
      exact ih (fun n m => c n (List.mem_cons_of_mem _ m))
  simp only [close,empty]
  rfl

theorem fixed (wf : NoFuture h) (ok : OwnOK e (project h)) :
    close xs (e,h) = some (e,h) ↔ Clean xs e := by
  refine ⟨?_,blank⟩
  intro step
  obtain ⟨f,k,_,pass,out,_⟩ := cleanup_spec xs wf ok
  have eq : some (f,k) = some (e,h) := pass.symm.trans step
  cases eq
  intro n mem
  simpa only [ite_eq_left mem] using out.names n

-- 量化所有整槽后缀。若某个局部名字还有绑定，单独读它就能区分两种边界。
theorem boundary (wf : NoFuture h) (ok : OwnOK e (project h)) :
    (∀ q : List Instr, Contract.seq (close xs) (scope xs (perform q)) (e,h) =
      scope xs (perform q) (e,h)) ↔ Clean xs e := by
  constructor
  · intro same n mem
    cases bound : e n with
    | none => rfl
    | some s =>
      obtain ⟨v,val⟩ := Option.isSome_iff_exists.mp ((ok.cover s).mpr ⟨n,bound⟩)
      obtain ⟨f,k,_,pass,out,_⟩ := cleanup_spec xs wf ok
      have gone : f n = none := by rw [out.names,ite_eq_left mem]
      have reject : perform [.read n] (f,k) = none := by
        simp [perform,evalWith,lower,resolve,gone]
      have read : perform [.read n] (e,h) = some (e,h.applyAt s v .read) := by
        simp [perform,evalWith,lower,resolve,bound,execute,Heap.step,Heap.lookup,val]
      have ok' : OwnOK e (project (h.applyAt s v .read)) := ok
      obtain ⟨a,b,_,done,_⟩ := cleanup_spec xs (noFuture_apply h wf s v .read) ok'
      have split := same [.read n]
      have ran : close xs (e,h) = some (f,k) := pass
      have last : close xs (e,h.applyAt s v .read) = some (a,b) := done
      simp only [scope,Contract.seq,ran,Option.bind_some,reject,Option.bind_none,read,last] at split
      contradiction
  · intro c q
    unfold Contract.seq
    rw [blank c]
    rfl

-- 外层只包含本层局部名字已腾空的合法状态。进入时沿用同一份表和堆。
abbrev Interior := { z : Env × Heap // NoFuture z.2 ∧ OwnOK z.1 (project z.2) }
abbrev Exterior (xs : List Name) := { s : Interior // Clean xs s.val.1 }
def enter (xs : List Name) : Exterior xs → Interior := Subtype.val

theorem leaves (xs : List Name) (s : Interior) :
    ∃ t : Exterior xs, close xs s.val = some (enter xs t).val := by
  obtain ⟨f,k,_,pass,out,ok,wf⟩ := cleanup_spec xs s.property.1 s.property.2
  have clean : Clean xs f := by
    intro n mem
    rw [out.names,ite_eq_left mem]
  exact ⟨⟨⟨(f,k),wf,ok⟩,clean⟩,pass⟩

def leave (xs : List Name) (s : Interior) : Exterior xs :=
  match pass : close xs s.val with
  | none => by
    exfalso
    obtain ⟨_,ok⟩ := leaves xs s
    rw [pass] at ok
    contradiction
  | some z =>
    have valid : (NoFuture z.2 ∧ OwnOK z.1 (project z.2)) ∧ Clean xs z.1 := by
      obtain ⟨t,ok⟩ := leaves xs s
      have eq := Option.some.inj (pass.symm.trans ok)
      rw [eq]
      exact ⟨t.val.property,t.property⟩
    ⟨⟨z,valid.1⟩,valid.2⟩

theorem close_eq (xs : List Name) (s : Interior) :
    close xs s.val = some (enter xs (leave xs s)).val := by
  unfold leave
  split <;> rename_i pass
  · obtain ⟨_,ok⟩ := leaves xs s
    rw [pass] at ok
    contradiction
  · exact pass

theorem retract (xs : List Name) (t : Exterior xs) : leave xs (enter xs t) = t := by
  have a : close xs (enter xs t).val = some (enter xs t).val := blank t.property
  exact Subtype.ext (Subtype.ext (Option.some.inj ((close_eq xs _).symm.trans a)))

theorem projection (xs : List Name) (s : Interior) :
    enter xs (leave xs (enter xs (leave xs s))) = enter xs (leave xs s) := by
  rw [retract]

theorem fuse {p : Contract.Step (Env × Heap)} {start : Env × Heap}
    (mid : p start = some (e,h)) (wf : NoFuture h) (valid : OwnOK e (project h)) :
    (∀ q : List Instr, Contract.seq (scope xs p) (scope xs (perform q)) start =
      scope xs (Contract.seq p (perform q)) start) ↔ Clean xs e := by
  simp only [scope,Contract.seq,mid,Option.bind_some]
  exact boundary wf valid

-- 名字沿单射 p 重新编号，只需把清理名单映到原来的名字空间。
private theorem pull_put (e : Env) (p : Name → Name) (inj : Function.Injective p) (n : Name) :
    put (e ∘ p) n none = (put e (p n) none) ∘ p := by
  funext z
  simp [put,inj.eq_iff]

theorem reindex_cleanup (e : Env) (p : Name → Name) (inj : Function.Injective p)
    (xs : List Name) :
    lower (e ∘ p) (cleanup (e ∘ p) xs) =
      (lower e (cleanup e (xs.map p))).map (fun (f,ops) => (f ∘ p,ops)) := by
  induction xs generalizing e with
  | nil => rfl
  | cons n ns ih =>
    cases found : e (p n) with
    | none => simp [cleanup,found,ih]
    | some s =>
      simp only [List.map_cons,cleanup,Function.comp_apply,found,lower,resolve,pull_put e p inj]
      simp [ih]
      cases lower (put e (p n) none) (cleanup (put e (p n) none) (ns.map p)) <;> rfl

-- 纯换名不改变释放的槽序列。两边的清理名单必须用同一个置换换名。
theorem rename_cleanup (e : Env) (x y : Name) (xs : List Name) :
    lower (transfer e x y) (cleanup (transfer e x y) xs) =
      (lower e (cleanup e (xs.map (swap x y)))).map
        (fun (f,ops) => (transfer f x y,ops)) := by
  exact reindex_cleanup e _ (Function.LeftInverse.injective (swap_twice x y)) xs

-- ret 必须在清理前就空，且不能属于本层清理范围。
theorem stage_move_last (e : Env) (x ret : Name) (xs : List Name) :
    Return.stage e x ret xs =
      if e ret = none ∧ ret ∉ xs then
        lower e (cleanup e (xs.map (swap x ret)) ++ [.move x ret])
      else none := by
  by_cases outside : ret ∈ xs
  · simp [Return.stage,outside]
  by_cases free : e ret = none
  · have keep : x ∉ xs.map (swap x ret) := by
      rintro hit
      obtain ⟨z,mem,eq⟩ := List.mem_map.mp hit
      have same := congrArg (swap x ret) eq
      rw [swap_twice] at same
      simp [swap] at same
      exact outside (same ▸ mem)
    simp only [Return.stage,outside,free,not_false_eq_true,and_self,ite_true,ite_false,
      lower_append,lower,resolve]
    cases run : lower e (cleanup e (xs.map (swap x ret))) with
    | none => cases e x <;> simp [rename_cleanup,run]
    | some pair =>
      obtain ⟨f,ops⟩ := pair
      have src : f x = e x := by rw [Target.cleanup_names run,ite_eq_right keep]
      have dst : f ret = none := by simp [Target.cleanup_names run,free]
      cases bound : e x <;> simp [src,dst,bound,rename_cleanup,run]
  · cases bound : e x <;> simp [Return.stage,outside,lower,resolve,bound,free]

-- 经任意多层临时名中转的返回也只需保留一次 Move。
theorem via_move_last {e : Env} {x ret : Name} {outer : List Name}
    {hops : List Return.Hop} {s : Slot} (bound : e x = some s) (fresh : e ret = none)
    (outside : ret ∉ Return.localsOf outer hops) (distinct : (hops.map Return.Hop.tmp).Nodup)
    (temps : ∀ h ∈ hops, e h.tmp = none ∧ h.tmp ≠ ret ∧ h.tmp ∉ h.locals) :
    Return.via e x ret outer hops =
      lower e (cleanup e ((Return.localsOf outer hops).map (swap x ret)) ++ [.move x ret]) := by
  rw [Return.collapse bound fresh outside distinct temps,stage_move_last,ite_eq_left ⟨fresh,outside⟩]

end SHITalgebra.Owner.ScopeExit
