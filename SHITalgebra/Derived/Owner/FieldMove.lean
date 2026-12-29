import SHITalgebra.Core.E.Program

/-! 所有权森林上的字段移交。名字表示根绑定或具体对象的字段位置。
    parent 描述包含关系，独立于分配来源。只移动，不创建、释放或复用槽。 -/
namespace SHITalgebra.Owner.FieldMove

-- none 为根位置；some p 为槽 p 上的字段。一个名字至多占有一个槽。
abbrev Parent := Name → Option Slot

inductive Reach (parent : Parent) (e : Env) : Option Slot → Prop
  | root : Reach parent e none
  | step {n s} : Reach parent e (parent n) → e n = some s → Reach parent e (some s)

-- 配合 E.State 已有的 OwnOK，每个对象只有一个所有者，且能沿有限路径回到根。
def Forest (parent : Parent) (e : Env) : Prop :=
  ∀ n s, e n = some s → Reach parent e (parent n)

-- 路径从目标的直接父对象往根列出所有者名。空路径仅能证明根位置。
def follows (parent : Parent) (e : Env) : List Name → Option Slot → Bool
  | [], k => k.isNone
  | n :: ns, k => k.isSome && e n == k && follows parent e ns (parent n)

-- 只验证给定路径并排除源位置。其余操作沿用 E 的单步。
def move (parent : Parent) (f : E.State) (x y : Name) (path : List Name) : Option E.State :=
  if follows parent f.env path (parent y) && !path.contains x then f.advance [.move x y]
  else none

variable {p : Parent} {e : Env} {t : Table} {x y : Name} {s : Slot}
  {k : Option Slot} {ns : List Name} {f g : E.State}

theorem witnessed : Reach p e k ↔ ∃ path, follows p e path k = true := by
  constructor
  · intro h
    induction h with
    | root => exact ⟨[],rfl⟩
    | @step n _ _ hit ih =>
      obtain ⟨path,ok⟩ := ih
      exact ⟨n :: path,by simp [follows,hit,ok]⟩
  · rintro ⟨path,ok⟩
    induction path generalizing k with
    | nil => cases k <;> simp [follows] at ok; exact .root
    | cons n path ih =>
      cases k <;> simp [follows] at ok
      exact .step (ih ok.2) ok.1

-- 任取非空的一组活槽，若每个槽的所有者都在组内，就与有限可达性矛盾。
-- 取环上的槽作 group，排除自环和任意长度的环。
theorem no_closed_group (forest : Forest p e) (group : Slot → Prop)
    (closed : ∀ n a, e n = some a → group a → ∃ b, p n = some b ∧ group b)
    (hit : e x = some s) : ¬group s := by
  have escape {j} (path : Reach p e j) : ∀ b, j = some b → ¬group b := by
    induction path with
    | root => simp
    | step _ edge ih =>
      intro b heq inside
      cases heq
      obtain ⟨a,eq,mem⟩ := closed _ _ edge inside
      exact ih a eq mem
  exact escape (.step (forest x s hit) hit) s rfl

-- 暂时遮住移出名之后，已验证的路径仍可用，当且仅当它不经过该名。
-- 必要性用到了 OwnOK.unique，否则可能存在另一条绕开的路径。
theorem still_reachable (ok : OwnOK e t) (seen : follows p e ns k = true) :
    Reach p (put e x none) k ↔ x ∉ ns := by
  induction ns generalizing k with
  | nil =>
    cases k <;> simp [follows] at seen
    exact iff_of_true .root (by simp)
  | cons n path ih =>
    cases k <;> simp [follows] at seen
    simp only [List.mem_cons,not_or]
    constructor
    · intro r
      cases r with
      | @step m _ prev hit =>
        have ne : m ≠ x := by intro eq; simp [put,eq] at hit
        have same := ok.unique (by simpa [put,ne] using hit) seen.1
        subst m
        exact ⟨Ne.symm ne,(ih seen.2).mp prev⟩
    · rintro ⟨ne,rest⟩
      exact .step ((ih seen.2).mpr rest) (by simp [put,Ne.symm ne,seen.1])


private theorem liftReach {after : Env} (h : Reach p e k)
    (step : ∀ n a, e n = some a → Reach p after (p n) → Reach p after (some a)) :
    Reach p after k := by
  induction h with
  | root => exact .root
  | step _ hit ih => exact step _ _ hit ih

-- 如果一条路径用到了新添的 y，则到达 y 所在父对象的那段前缀已经足够。
private theorem before_insert {base : Env}
    (agree : ∀ n, n ≠ y → e n = base n) (h : Reach p e k) :
    Reach p base k ∨ Reach p base (p y) := by
  induction h with
  | root => exact .inl .root
  | @step n _ _ hit ih =>
    rcases ih with prev | done
    · by_cases eq : n = y
      · subst n; exact .inr prev
      · exact .inl (.step prev ((agree n eq).symm.trans hit))
    · exact .inr done

-- 旧森林中摘下 x，只有新父对象仍可达时，接入 y 才能恢复整片森林。
theorem transfer_iff (ok : OwnOK e t) (forest : Forest p e)
    (src : e x = some s) (dst : e y = none) :
    Forest p (transfer e x y) ↔ Reach p (put e x none) (p y) := by
  obtain ⟨_,_,gone,hit,rest⟩ := move_spec ok src dst
  have agree (n) (ny : n ≠ y) : transfer e x y n = put e x none n := by
    by_cases nx : n = x
    · subst n; simpa [put] using gone
    · simpa [put,nx] using rest n nx ny
  constructor
  · intro h
    exact (before_insert agree (h y s hit)).elim id id
  · intro base
    have parent : Reach p (transfer e x y) (p y) := by
      apply liftReach base
      intro n a hn prev
      by_cases ny : n = y
      · subst n; simp [put,dst] at hn
      · exact .step prev ((agree n ny).trans hn)
    intro n a post
    by_cases ny : n = y
    · subst n; exact parent
    have nx : n ≠ x := by rintro rfl; rw [gone] at post; contradiction
    rw [rest n nx ny] at post
    apply liftReach (forest n a post)
    intro j u hj prev
    by_cases jx : j = x
    · subst j; rw [src] at hj; cases hj; exact .step parent hit
    · have jy : j ≠ y := by rintro rfl; rw [dst] at hj; contradiction
      exact .step prev ((rest j jx jy).trans hj)

theorem advance_iff (forest : Forest p f.env) (step : f.advance [.move x y] = some g) :
    Forest p g.env ↔ Reach p (put f.env x none) (p y) := by
  have run := Frame.advance_iff.mp step
  cases src : f.env x with
  | none => simp [evalWith,lower,resolve,src] at run
  | some a =>
    cases dst : f.env y with
    | some _ => simp [evalWith,lower,resolve,src,dst] at run
    | none =>
      rw [move_unchanged Table.step f.table src dst] at run
      have names := (Prod.mk.inj (Option.some.inj run)).1
      rw [← names]
      exact transfer_iff f.owns forest src dst

theorem preserves_iff (forest : Forest p f.env) (seen : follows p f.env ns (p y) = true)
    (step : f.advance [.move x y] = some g) : Forest p g.env ↔ x ∉ ns :=
  (advance_iff forest step).trans (still_reachable f.owns seen)

theorem checked_iff (forest : Forest p f.env) :
    move p f x y ns = some g ↔ follows p f.env ns (p y) = true ∧
      f.advance [.move x y] = some g ∧ Forest p g.env := by
  unfold move
  split <;> rename_i guard
  · simp at guard
    exact ⟨fun step => ⟨guard.1,step,(preserves_iff forest guard.1 step).mpr guard.2⟩,
      fun h => h.2.1⟩
  · constructor
    · intro h; contradiction
    · rintro ⟨path,step,after⟩
      have ne := (preserves_iff forest path step).mp after
      simp [path,ne] at guard

-- 路径只是见证。每次保持森林的 E 单步都存在一条能被检查器接受的路径。
theorem exists_path_iff (forest : Forest p f.env) :
    (∃ path, move p f x y path = some g) ↔ f.advance [.move x y] = some g ∧ Forest p g.env := by
  constructor
  · rintro ⟨_,h⟩
    exact ((checked_iff forest).mp h).2
  · rintro ⟨step,after⟩
    have prev : Reach p f.env (p y) := by
      apply liftReach ((advance_iff forest step).mp after)
      intro n a hit h
      by_cases eq : n = x
      · simp [put,eq] at hit
      · exact .step h (by simpa [put,eq] using hit)
    obtain ⟨path,seen⟩ := witnessed.mp prev
    exact ⟨path,(checked_iff forest).mpr ⟨seen,step,after⟩⟩

end SHITalgebra.Owner.FieldMove
