import SHITalgebra.Core.E.DepParallel

/-! 根作用域提供可重复使用的能力。输入是带显式请求的模型程序。
资源投影只给 E 做检查，实际执行必须保留宿主请求。 -/
namespace SHITalgebra.E.Capability
open Owner

abbrev Key := Nat

inductive Code where
  | resource (p : Program)
  | request (k : Key)
  | seq (a b : Code)
  | branch (a b : Code)
  | loop (body : Code)

def Code.resources : Code → Program
  | .resource p => p
  | .request _ => .block []
  | .seq a b => .seq a.resources b.resources
  | .branch a b => .branch a.resources b.resources
  | .loop a => .loop a.resources

-- 列表按集合包含关系比较。循环体只取一次摘要。
def Code.needs : Code → List Key
  | .resource _ => []
  | .request k => [k]
  | .seq a b | .branch a b => a.needs ++ b.needs
  | .loop a => a.needs

def within (c : Code) (limit : List Key) := c.needs.all (limit.contains ·)

def check (host : List Key) (c : Code) : Option Plan :=
  if within c host then E.Program.check c.resources else none

variable {c : Code} {q : Plan} {host limit ks : List Key} {xs ys : List Instr}
  {full : Bool} {f g : State}

theorem within_iff : within c limit = true ↔ ∀ k ∈ c.needs, k ∈ limit := by
  simp [within]

theorem checked : check host c = some q ↔ E.Program.check c.resources = some q ∧
    ∀ k ∈ c.needs, k ∈ host := by
  rw [← within_iff]
  unfold check
  split <;> simp_all

-- 跟随同一条控制流，记录所有已发出的请求。允许在请求之前暂停。
inductive Trace : Code → Plan → List Instr → List Key → Bool → Prop where
  | resource {p q xs full} : Observe q xs full → Trace (.resource p) q xs [] full
  | pause {k} : Trace (.request k) (.block []) [] [] false
  | issued {k} : Trace (.request k) (.block []) [] [k] true
  | left {a b l r xs ks full} : Trace a l xs ks full → Trace (.branch a b) (.branch l r) xs ks full
  | right {a b l r xs ks full} : Trace b r xs ks full → Trace (.branch a b) (.branch l r) xs ks full
  | first {a b l r xs ks} : Trace a l xs ks false → Trace (.seq a b) (.seq l r) xs ks false
  | next {a b l r xs ys ks js full} : Trace a l xs ks true → Trace b r ys js full →
      Trace (.seq a b) (.seq l r) (xs ++ ys) (ks ++ js) full
  | stop {a l} : Trace (.loop a) (.loop l) [] [] true
  | inside {a l xs ks} : Trace a l xs ks false → Trace (.loop a) (.loop l) xs ks false
  | again {a l xs ys ks js full} : Trace a l xs ks true → Trace (.loop a) (.loop l) ys js full →
      Trace (.loop a) (.loop l) (xs ++ ys) (ks ++ js) full

theorem Trace.observe (seen : Trace c q xs ks full) : Observe q xs full := by
  induction seen with
  | resource h => exact h
  | pause => exact .cut (by simp)
  | issued => exact .done
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | first _ ih => exact .first ih
  | next _ _ a b => exact .next a b
  | stop => exact .stop
  | inside _ ih => exact .inside ih
  | again _ _ a b => exact .again a b

theorem Trace.bound (seen : Trace c q xs ks full) : ∀ k ∈ ks, k ∈ c.needs := by
  induction seen <;> simp only [Code.needs,List.mem_append,List.not_mem_nil] at * <;> grind

def Fits : Code → Plan → Prop
  | .resource _, _ => True
  | .request _, .block ops => ops = []
  | .seq a b, .seq l r | .branch a b, .branch l r => Fits a l ∧ Fits b r
  | .loop a, .loop l => Fits a l
  | _, _ => False

theorem fits (pass : build f c.resources = some (g,q)) : Fits c q := by
  induction c generalizing f g q with
  | resource => trivial
  | request =>
    simp [Code.resources,build,Frame.advance] at pass
    grind [Fits]
  | seq a b ih jh =>
    rw [Code.resources,build] at pass
    obtain ⟨⟨m,l⟩,left,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_,r⟩,right,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨ih left,jh right⟩
  | branch a b ih jh =>
    rw [Code.resources,build] at pass
    obtain ⟨⟨m,l⟩,left,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_,r⟩,right,eq⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at eq
    split at eq
    · cases eq; exact ⟨ih left,jh right⟩
    · contradiction
  | loop a ih =>
    rw [Code.resources,build] at pass
    obtain ⟨⟨m,l⟩,body,eq⟩ := Option.bind_eq_some_iff.mp pass
    dsimp only at eq
    split at eq
    · cases eq; exact ih body
    · contradiction

-- 反向也成立，不能通过遗漏某条 E 轨迹来避开授权检查。
theorem lift (fit : Fits c q) (seen : Observe q xs full) : ∃ ks, Trace c q xs ks full := by
  induction seen generalizing c with
  | cut pre =>
    cases c <;> simp only [Fits] at fit <;> try contradiction
    · exact ⟨_,.resource (.cut pre)⟩
    · rw [fit] at pre ⊢
      simp at pre
      subst_vars
      exact ⟨_,.pause⟩
  | done =>
    cases c <;> simp only [Fits] at fit <;> try contradiction
    · exact ⟨_,.resource .done⟩
    · rw [fit]; exact ⟨_,.issued⟩
  | pause h | returned h =>
    cases c <;> simp only [Fits] at fit <;> try contradiction
    first | exact ⟨_,.resource (.pause h)⟩ | exact ⟨_,.resource (.returned h)⟩
  | mixed bs h =>
    cases c <;> simp only [Fits] at fit <;> try contradiction
    exact ⟨_,.resource (.mixed bs h)⟩
  | left h ih =>
    cases c <;> simp only [Fits] at fit <;> try contradiction
    · exact ⟨_,.resource (.left h)⟩
    · obtain ⟨_,t⟩ := ih fit.1; exact ⟨_,.left t⟩
  | right h ih =>
    cases c <;> simp only [Fits] at fit <;> try contradiction
    · exact ⟨_,.resource (.right h)⟩
    · obtain ⟨_,t⟩ := ih fit.2; exact ⟨_,.right t⟩
  | first h ih =>
    cases c <;> simp only [Fits] at fit <;> try contradiction
    · exact ⟨_,.resource (.first h)⟩
    · obtain ⟨_,t⟩ := ih fit.1; exact ⟨_,.first t⟩
  | next l r ih jh =>
    cases c <;> simp only [Fits] at fit <;> try contradiction
    · exact ⟨_,.resource (.next l r)⟩
    · obtain ⟨_,a⟩ := ih fit.1
      obtain ⟨_,b⟩ := jh fit.2
      exact ⟨_,.next a b⟩
  | stop =>
    cases c <;> simp only [Fits] at fit <;> try contradiction
    · exact ⟨_,.resource .stop⟩
    · exact ⟨_,.stop⟩
  | inside h ih =>
    cases c <;> simp only [Fits] at fit <;> try contradiction
    · exact ⟨_,.resource (.inside h)⟩
    · obtain ⟨_,t⟩ := ih fit; exact ⟨_,.inside t⟩
  | again l r ih jh =>
    cases c <;> simp only [Fits] at fit <;> try contradiction
    · exact ⟨_,.resource (.again l r)⟩
    · obtain ⟨_,a⟩ := ih fit
      obtain ⟨_,b⟩ := jh (c := .loop _) fit
      exact ⟨_,.again a b⟩

theorem coverage (ok : check host c = some q) :
    Observe q xs full ↔ ∃ ks, Trace c q xs ks full :=
  ⟨lift (fits (E.Program.check_iff.mp (checked.mp ok).1)),fun ⟨_,seen⟩ => seen.observe⟩

theorem authorized (ok : check host c = some q) (seen : Trace c q xs ks full) :
    ∀ k ∈ ks, k ∈ host :=
  fun k hit => (checked.mp ok).2 k (seen.bound k hit)

theorem declared (bound : within c limit = true) (seen : Trace c q xs ks full) :
    ∀ k ∈ ks, k ∈ limit :=
  fun k hit => (within_iff.mp bound) k (seen.bound k hit)

theorem safe_prefix (ok : check host c = some q) (seen : Trace c q xs ks full) (pre : ys <+: xs) :
    (∀ k ∈ ks, k ∈ host) ∧
    Owner.SafeRun ys := by
  exact ⟨authorized ok seen,E.Program.safe_prefix (checked.mp ok).1 seen.observe pre⟩

theorem closed (ok : check host c = some q) (seen : Trace c q xs ks true) :
    (∀ k ∈ ks, k ∈ host) ∧
    Owner.ClosedRun xs :=
  ⟨authorized ok seen,E.Program.closed (checked.mp ok).1 seen.observe⟩

theorem accepts : (check host c).isSome = true ↔
    Member Frame.start c.resources Frame.start ∧ within c host = true := by
  simp only [Option.isSome_iff_exists,checked,within_iff,Member,E.Program.check_iff,exists_and_right]

-- 已闭合的资源前段不改变后段的授权判定。
theorem closed_front {front : Program} {out : Plan} (accepted : E.Program.check front = some out) :
    (check host (.seq (.resource front) c)).isSome = true ↔
      (check host c).isSome = true := by
  rw [accepts,accepts,Code.resources,E.seq_iff]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨m,⟨plan,entry⟩,tail⟩
    have same := Option.some.inj (entry.symm.trans (E.Program.check_iff.mp accepted))
    have frame : m = Frame.start := congrArg Prod.fst same
    exact frame ▸ tail
  · exact fun tail => ⟨Frame.start,⟨_,E.Program.check_iff.mp accepted⟩,tail⟩

-- 换成任一通过验证的交错，都不改变后续能力要求。
theorem parallel {before after : Dep.Flow.Code} {a b : List Split.Event}
    {t : List Storage.SplitCommute.Tagged} {fragment : Dep.Flow.Code}
    (ok : Dep.Flow.Parallel.instantiate before a b t after = some fragment) :
    (check host (.seq (.resource fragment.program) c)).isSome = true ↔
      (check host c).isSome = true := by
  exact closed_front (Dep.Flow.Parallel.instantiated ok).2.2

end SHITalgebra.E.Capability
