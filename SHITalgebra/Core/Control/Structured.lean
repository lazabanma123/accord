import SHITalgebra.Core.Control.Nested

/-! 已生成清理指令的整槽片段。只把正常出口交给后段，返回出口直接交给调用者。
观察可停在一条指令之后，不必先构造整个程序的终止执行。 -/
namespace SHITalgebra.Owner.Structured

inductive Port where
  | next
  | caller
  deriving DecidableEq, Repr

inductive Code where
  | block (ops : List Instr) (dest : Port)
  | branch (yes no : Code)
  | seq (first rest : Code)
  | nested (plan : Nested.Plan)

-- none 表示仅观察到前缀。这里不查询检查器，也不预先排除非法的指令序列。
inductive Observe : Code → List Instr → Option Port → Prop where
  | cut {xs ys d} : xs <+: ys → Observe (.block ys d) xs none
  | done {xs d} : Observe (.block xs d) xs (some d)
  | yes {a b xs d} : Observe a xs d → Observe (.branch a b) xs d
  | no {a b xs d} : Observe b xs d → Observe (.branch a b) xs d
  | pause {a b xs} : Observe a xs none → Observe (.seq a b) xs none
  | leave {a b xs} : Observe a xs (some .caller) → Observe (.seq a b) xs (some .caller)
  | pass {a b xs ys d} : Observe a xs (some .next) → Observe b ys d →
      Observe (.seq a b) (xs ++ ys) d
  | inside {plan xs} (s : Nested.Schedule) : xs <+: (Nested.run plan [s]).code →
      Observe (.nested plan) xs none
  | returned {plan} (s : Nested.Schedule) :
      Observe (.nested plan) (Nested.run plan [s]).code (some .caller)

variable {aliases : List Alias}

-- E 只用静态表。未到达的出口没有约束。嵌套程序沿用已有的词法跳转检查。
inductive E : Frame aliases → Code → Frame aliases → Frame aliases → Prop where
  | next {f g r : Frame aliases} {xs} : f.advance xs = some g → E f (.block xs .next) g r
  | caller {f g r : Frame aliases} {xs} : f.advance xs = some r → E f (.block xs .caller) g r
  | branch {f g r a b} : E f a g r → E f b g r → E f (.branch a b) g r
  | seq {f m g r a b} : E f a m r → E m b g r → E f (.seq a b) g r
  | nested {f g r plan} {source : Nested.Program} :
      Nested.check f source = some (r,plan) → E f (.nested plan) g r

variable {f m g r : Frame aliases} {p : Code} {xs : List Instr} {d : Option Port}

def Meets (f g r : Frame aliases) (xs : List Instr) : Option Port → Prop
  | none => ∃ k, f.advance xs = some k
  | some .next => f.advance xs = some g
  | some .caller => f.advance xs = some r

private theorem split {ys : List Instr} (h : f.advance (xs ++ ys) = some g) :
    ∃ k, f.advance xs = some k ∧ k.advance ys = some g := by
  rw [Frame.advance_iff,eval_append] at h
  obtain ⟨⟨e,t⟩,a,b⟩ := Option.bind_eq_some_iff.mp h
  unfold Frame.advance
  split
  · rename_i bad
    simp [a] at bad
  · rename_i ok
    rw [a] at ok
    cases ok
    exact ⟨_,rfl,Frame.advance_iff.mpr b⟩

private theorem cut {ys : List Instr} (full : f.advance ys = some m) (pre : xs <+: ys) :
    Meets f g r xs none := by
  obtain ⟨tail,rfl⟩ := pre
  obtain ⟨k,h,_⟩ := split full
  exact ⟨k,h⟩

private theorem append {ys : List Instr} (first : f.advance xs = some m)
    (rest : Meets m g r ys d) : Meets f g r (xs ++ ys) d := by
  cases d with
  | none =>
    obtain ⟨k,h⟩ := rest
    exact ⟨k,Target.cat first h⟩
  | some dest => cases dest <;> exact Target.cat first rest

theorem checked (ok : E f p g r) (seen : Observe p xs d) : Meets f g r xs d := by
  induction ok generalizing xs d with
  | next h | caller h =>
    cases seen with
    | cut pre => exact cut h pre
    | done => exact h
  | branch _ _ left right =>
    cases seen with
    | yes a => exact left a
    | no b => exact right b
  | seq _ _ first rest =>
    cases seen with
    | pause a => exact first a
    | leave a => exact first a
    | pass a b => exact append (first a) (rest b)
  | nested h =>
    cases seen with
    | inside s pre => exact cut (Nested.path_checked h s) pre
    | returned s => exact Nested.path_checked h s

-- 在参考堆上验证实际运行。出口约束含全部活槽、名字和底层别名，允许载荷不同。
theorem sound {h : Heap} (ok : E f p g r) (wf : NoFuture h) (entry : project h = f.table)
    (seen : Observe p xs d) :
    ∃ e k, evalWith Heap.step f.env h xs = some (e,k) ∧ OwnOK e (project k) ∧ NoFuture k ∧
      (d = some .next → e = g.env ∧ project k = g.table) ∧
      (d = some .caller → e = r.env ∧ project k = r.table) := by
  have step := checked ok seen
  have endPoint : ∃ t, f.advance xs = some t ∧
      (d = some .next → t = g) ∧ (d = some .caller → t = r) := by
    cases d with
    | none =>
      obtain ⟨t,run⟩ := step
      exact ⟨t,run,by simp⟩
    | some dest =>
      cases dest
      · exact ⟨g,step,by simp⟩
      · exact ⟨r,step,by simp⟩
  obtain ⟨t,run,next,ret⟩ := endPoint
  have typed := Frame.advance_iff.mp run
  rw [← entry] at typed
  obtain ⟨owns,k,ran,proj,safe⟩ := Owner.sound wf (entry.symm ▸ f.owns) typed
  exact ⟨_,k,ran,proj.symm ▸ owns,safe,fun eq => next eq ▸ ⟨rfl,proj⟩,
    fun eq => ret eq ▸ ⟨rfl,proj⟩⟩

-- 具体实例。一臂提前返回，另一臂经后段返回。两条路径只在调用者处比较。
def early (yes no tail : List Instr) : Code :=
  .seq (.branch (.block yes .caller) (.block no .next)) (.block tail .caller)

def checkEarly (f : Frame aliases) (yes no tail : List Instr) :=
  f.join? fun b => some (if b then yes else no ++ tail)

theorem early_iff {yes no tail : List Instr} :
    checkEarly f yes no tail = some r ↔ E f (early yes no tail) g r := by
  rw [checkEarly,Frame.join_iff]
  constructor
  · intro joined
    have left : f.advance yes = some r := Frame.advance_iff.mpr (joined true)
    have right : f.advance (no ++ tail) = some r := Frame.advance_iff.mpr (joined false)
    obtain ⟨k,first,rest⟩ := split right
    exact .seq (.branch (.caller left) (.next first)) (.caller rest)
  · intro ok b
    cases b
    · exact Frame.advance_iff.mp (show f.advance (no ++ tail) = some r from
        checked ok (.pass (.no .done) .done))
    · exact Frame.advance_iff.mp (show f.advance yes = some r from
        checked ok (.leave (.yes .done)))

-- 两臂相等仍可能一起泄漏。无输入、无资源输出的函数必须回到空表。
def closedEarly (yes no tail : List Instr) : Bool :=
  Target.agrees Frame.start (some yes) [] &&
  Target.agrees Frame.start (some (no ++ tail)) []

theorem closed_iff {yes no tail : List Instr} :
    closedEarly yes no tail = true ↔
      E Frame.start (early yes no tail) Frame.start Frame.start := by
  have idle : Frame.start.advance [] = some Frame.start := Frame.advance_iff.mpr rfl
  rw [closedEarly,Bool.and_eq_true,Target.agrees_iff idle,Target.agrees_iff idle,
    ← early_iff,checkEarly,Frame.join_iff]
  constructor
  · rintro ⟨left,right⟩ b
    cases b
    · exact Frame.advance_iff.mp right
    · exact Frame.advance_iff.mp left
  · intro both
    exact ⟨Frame.advance_iff.mpr (both true),Frame.advance_iff.mpr (both false)⟩

theorem closed (ok : E Frame.start p Frame.start Frame.start) {dest : Port}
    (seen : Observe p xs (some dest)) :
    ∃ h, Owner.run xs = some (empty,h) ∧ NoFuture h ∧ ∀ s, h.data s = none := by
  have wf : NoFuture {} := by intro a r k h; cases h
  obtain ⟨e,h,ran,owns,safe,next,ret⟩ := sound ok wf rfl seen
  have eq : e = empty := by
    cases dest
    · exact (next rfl).1
    · exact (ret rfl).1
  subst e
  exact ⟨h,ran,safe,fun s => by simpa [project,empty] using owns.cover s⟩

end SHITalgebra.Owner.Structured
