import SHITalgebra.Derived.Algebra.Rebind

/-! 循环交回相同的所有者帧时，未在循环内创建的入口槽在每个前缀保持存活。
利用这一条件，把外层新增的依赖带过已经检查的内层循环。 -/
namespace SHITalgebra.E.Dep.Flow
open Owner
open Renew (Cursor Cmd OK LiveThrough)

def creates : Instr → List Slot
  | .create _ c _ => [c]
  | _ => []

def Code.created : Code → List Slot
  | .block ops => (ops.map Cmd.instr).flatMap creates
  | .seq a b | .branch a b => a.created ++ b.created
  | .loop body => body.created

variable {p : Code} {s t u : Cursor} {h k : Heap} {xs : List Instr} {c : Slot}

private def Within (xs : List Instr) (cs : List Slot) :=
  ∀ c ∈ xs.flatMap creates, c ∈ cs

private theorem Within.append {ys : List Instr} {cs ds : List Slot}
    (l : Within xs cs) (r : Within ys ds) : Within (xs ++ ys) (cs ++ ds) := by
  intro c mem
  rw [List.flatMap_append,List.mem_append] at mem
  exact List.mem_append.mpr (mem.imp (l c) (r c))

-- 补全的是资源计划允许的有限观察，不要求实际循环终止。
private structure Paths (q : Plan) (cs : List Slot) : Prop where
  path : ∃ xs, Observe q xs true
  finish : ∀ {xs}, Observe q xs false → ∃ ys, Observe q (xs ++ ys) true
  bound : ∀ {xs}, Observe q xs true → Within xs cs

private theorem Paths.loop {q : Plan} {cs : List Slot} (h : Paths q cs) :
    Paths (.loop q) cs := by
  refine ⟨⟨_,.stop⟩,?_,?_⟩
  · intro xs seen
    generalize eq : Plan.loop q = w at seen
    generalize flag : false = b at seen
    induction seen <;> cases eq <;> cases flag
    · rename_i part _
      obtain ⟨ys,done⟩ := h.finish part
      exact ⟨ys,by simpa using Observe.again done .stop⟩
    · rename_i first _ _ ih
      obtain ⟨ys,done⟩ := ih rfl rfl
      exact ⟨ys,by simpa using Observe.again first done⟩
  · intro xs seen
    generalize eq : Plan.loop q = w at seen
    generalize flag : true = b at seen
    induction seen <;> cases eq <;> cases flag
    · simp [Within]
    · rename_i first _ _ ih
      intro c mem
      simpa using (h.bound first |>.append (ih rfl rfl)) c mem

private theorem paths (p : Code) : Paths p.plan p.created := by
  induction p with
  | block ops =>
    simp only [Code.plan,Code.created]
    refine ⟨⟨_,.done⟩,?_,?_⟩
    · intro xs seen
      cases seen with
      | cut pre =>
        obtain ⟨ys,eq⟩ := pre
        exact ⟨ys,by rw [eq]; exact .done⟩
    · intro xs seen
      cases seen
      exact fun _ mem => mem
  | seq a b l r =>
    obtain ⟨_,one⟩ := l.path
    obtain ⟨_,two⟩ := r.path
    simp only [Code.plan,Code.created]
    refine ⟨⟨_,.next one two⟩,?_,?_⟩
    · intro xs seen
      cases seen with
      | first pre =>
        obtain ⟨ys,done⟩ := l.finish pre
        exact ⟨_,by rw [← List.append_assoc]; exact .next done two⟩
      | next first pre =>
        obtain ⟨ys,done⟩ := r.finish pre
        exact ⟨ys,by rw [List.append_assoc]; exact .next first done⟩
    · intro xs seen
      cases seen with
      | next first last => exact (l.bound first).append (r.bound last)
  | branch a b l r =>
    obtain ⟨_,one⟩ := l.path
    simp only [Code.plan,Code.created]
    refine ⟨⟨_,.left one⟩,?_,?_⟩
    · intro xs seen
      cases seen with
      | left pre =>
        obtain ⟨_,done⟩ := l.finish pre
        exact ⟨_,.left done⟩
      | right pre =>
        obtain ⟨_,done⟩ := r.finish pre
        exact ⟨_,.right done⟩
    · intro xs seen
      cases seen with
      | left part => exact fun c e => List.mem_append_left _ (l.bound part c e)
      | right part => exact fun c e => List.mem_append_right _ (r.bound part c e)
  | loop _ ih => exact ih.loop

-- 单步中，创建是空槽变活的唯一方式，释放是活槽变空的唯一方式。
private theorem live_step {e f : Env} {v w : Table} {i : Instr} {ops : List Op}
    (res : resolve e i = some (f,ops)) (ran : execute Table.step v ops = some w) :
    w.live c = true ↔ (c ∈ creates i ∨ v.live c = true) ∧ Op.use (.slot c) .free ∉ ops := by
  cases i with
  | create x s n =>
    simp [resolve] at res
    rw [← res.2.2] at ran ⊢
    simp [execute,Table.step] at ran
    rw [← ran.2]
    by_cases eq : c = s <;> simp [creates,put,eq]
  | move =>
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp res
    split at next <;> cases next
    cases ran
    simp [creates]
  | read | write | free =>
    obtain ⟨s,_,found⟩ := Option.bind_eq_some_iff.mp res
    cases found
    simp [execute,Table.step,Table.lookup] at ran
    rw [← ran.2]
    by_cases eq : c = s <;> simp [creates,Table.applyAt,put,eq]

variable {e f : Env} {v w : Table} {ops : List Op}

-- 只限由所有者指令解析出的操作。原始 Op 还可以经别名释放。
theorem liveThrough_iff_noFree (pass : evalWith Table.step e v xs = some (f,w))
    (lo : lower e xs = some (f,ops)) (alive : v.live c = true) :
    LiveThrough e v c xs ↔ Op.use (.slot c) .free ∉ ops := by
  induction xs generalizing e v ops with
  | nil => cases lo; simp [LiveThrough]
  | cons i xs ih =>
    rw [← List.singleton_append,eval_append] at pass
    obtain ⟨⟨mid,tbl⟩,first,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_,_⟩,res,more⟩ := Option.bind_eq_some_iff.mp lo
    obtain ⟨⟨_,_⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have split := first
    simp [evalWith,lower,res,Option.bind_eq_some_iff] at split
    obtain ⟨exec,rfl⟩ := split
    have next := live_step (c := c) res exec
    simp [alive] at next
    simp only [LiveThrough,first,Option.some.injEq,exists_eq_left',List.mem_append,not_or]
    rw [← next]
    exact and_congr_right (ih rest tail)

private theorem stillLive (pass : evalWith Table.step e v xs = some (f,w))
    (alive : v.live c = true) (keep : LiveThrough e v c xs) : w.live c = true := by
  induction xs generalizing e v with
  | nil => cases pass; exact alive
  | cons i xs ih =>
    obtain ⟨⟨_,_⟩,first,live,tail⟩ := keep
    rw [← List.singleton_append,eval_append,first] at pass
    exact ih pass live tail

private theorem noBirth (pass : evalWith Table.step e v xs = some (f,w))
    (absent : c ∉ xs.flatMap creates) (last : w.live c = true) :
    v.live c = true ∧ LiveThrough e v c xs := by
  induction xs generalizing e v with
  | nil => cases pass; exact ⟨last,trivial⟩
  | cons i xs ih =>
    rw [← List.singleton_append,eval_append] at pass
    obtain ⟨⟨mid,tbl⟩,first,rest⟩ := Option.bind_eq_some_iff.mp pass
    simp only [List.flatMap_cons,List.mem_append,not_or] at absent
    obtain ⟨live,tail⟩ := ih rest absent.2
    refine ⟨?_,(mid,tbl),first,live,tail⟩
    cases found : resolve e i with
    | none => simp [evalWith,lower,found] at first
    | some pair =>
      obtain ⟨_,_⟩ := pair
      simp [evalWith,lower,found,Option.bind_eq_some_iff] at first
      exact ((live_step found first.1).mp live).1.resolve_left absent.1

-- 同一入口和出口帧下，未创建过的父槽在暂停处也仍是原实例。
theorem Safe.unreplaced {full : Bool} (pass : Safe t t p.plan)
    (ok : NoFuture h) (entry : project h = t.frame.table) (seen : Observe p.plan xs full)
    (result : Result t u h k xs) (alive : t.frame.table.live c = true)
    (absent : c ∉ p.created) : LiveThrough t.frame.env t.frame.table c xs := by
  obtain ⟨ys,whole⟩ : ∃ ys, Observe p.plan (xs ++ ys) true := by
    cases full
    · exact (paths p).finish seen
    · exact ⟨[],by simpa⟩
  obtain ⟨m,last,final,post⟩ := pass ok entry whole
  have endLive : m.frame.table.live c = true := by rw [post rfl]; exact alive
  have wholeLive := noBirth (Frame.advance_iff.mp final.advance)
    (fun mem => absent ((paths p).bound whole c mem)) endLive
  exact ((LiveThrough.append_iff (Frame.advance_iff.mp result.advance)).mp wholeLive.2).1

-- 只在证明中构造暂停时的表。原表已有的边照常使用原来的连续性证明。
private def extend (u s : Cursor) : Cursor :=
  { u with links := u.links ++ s.links.filter fun e =>
      u.frame.table.live e.1 && u.frame.table.live e.2 }

private theorem extend_ok (ok : OK u) : OK (extend u s) := by
  refine ⟨?_,?_,ok.providers⟩
  · intro c p mem
    simp only [extend,List.mem_append,List.mem_filter,Bool.and_eq_true] at mem
    exact mem.elim (fun e => ok.current e) (fun e => e.2.1)
  · intro c p mem live
    simp only [extend,List.mem_append,List.mem_filter,Bool.and_eq_true] at mem
    exact mem.elim (fun e => ok.valid e live) (fun e => e.2.2)

-- 新增依赖只要求子实例连续时父实例也连续。检查器另行核对分配资格。
theorem Safe.extendLinks (pass : Safe t t p.plan) (ok : OK s) (good : OK t)
    (eq : s.frame = t.frame)
    (extra : ∀ ⦃h xs full u k c a⦄, NoFuture h → project h = t.frame.table →
      Observe p.plan xs full → Result t u h k xs → (c,a) ∈ s.links → (c,a) ∉ t.links →
      LiveThrough t.frame.env t.frame.table c xs → LiveThrough t.frame.env t.frame.table a xs) :
    Safe s (join t s) p.plan := by
  intro h xs full wf entry seen
  have start := entry.trans (congrArg Frame.table eq)
  obtain ⟨m,k,result,post⟩ := pass wf start seen
  have more : Result s (extend m s) h k xs := by
    refine ⟨⟨by rw [eq]; exact result.advance,?_⟩,by rw [eq]; exact result.ran,
      result.proj,result.safe,extend_ok result.good⟩
    intro c a edge
    rw [eq]
    intro keep
    by_cases old : (c,a) ∈ t.links
    · obtain ⟨carry,alive⟩ := result.kept old keep
      exact ⟨List.mem_append_left _ carry,alive⟩
    have child := ok.current edge
    have parent := ok.valid edge child
    rw [eq] at child parent
    have held := extra wf start seen result edge old keep
    refine ⟨List.mem_append_right _ (List.mem_filter.mpr ⟨edge,(Bool.and_eq_true ..).mpr ?_⟩),held⟩
    have typed := Frame.advance_iff.mp result.advance
    exact ⟨stillLive typed child keep,stillLive typed parent held⟩
  cases full
  · exact ⟨_,k,more,by simp⟩
  · have endAt := post rfl
    subst m
    refine ⟨_,k,more.widen (join_ok good ok eq.symm) rfl ?_,fun _ => rfl⟩
    intro c a mem
    exact links_iff.mpr ((List.mem_append.mp mem).imp_right fun h => (List.mem_filter.mp h).1)

-- 允许新边指向未重建的父槽。检查器另外核对原结论要求的分配资格。
theorem Safe.extraLinks (pass : Safe t t p.plan) (ok : OK s) (good : OK t)
    (eq : s.frame = t.frame)
    (extra : ∀ ⦃c a⦄, (c,a) ∈ s.links → (c,a) ∉ t.links → a ∉ p.created) :
    Safe s (join t s) p.plan := by
  apply pass.extendLinks ok good eq
  intro h xs full u k c a wf start seen result edge old _
  exact pass.unreplaced wf start seen result (eq ▸ ok.valid edge (ok.current edge)) (extra edge old)

def compatibleWith (s t : Cursor) (allow : Slot → Slot → Bool) : Bool :=
  t.allocators.all s.allocators.contains &&
    s.links.all fun e => t.links.contains e || allow e.1 e.2

theorem compatibleWith_iff {allow : Slot → Slot → Bool} : compatibleWith s t allow = true ↔
    (∀ a ∈ t.allocators, a ∈ s.allocators) ∧
    (∀ ⦃c a⦄, (c,a) ∈ s.links → (c,a) ∉ t.links → allow c a = true) := by
  simp only [compatibleWith,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true,Prod.forall]
  grind

-- 回放不会凭空恢复首次检查时已经失去的资格，也不会丢掉新入口的边。
theorem compatibleWith_join {allow : Slot → Slot → Bool} (pass : compatibleWith s t allow = true) :
    (∀ a, a ∈ (join t s).allocators ↔ a ∈ t.allocators) ∧
    (∀ e ∈ s.links, e ∈ (join t s).links) := by
  refine ⟨fun a => providers_iff.trans ⟨And.left,fun h => ⟨h,(compatibleWith_iff.mp pass).1 _ h⟩⟩,?_⟩
  exact fun ⟨_,_⟩ mem => links_iff.mpr (.inr mem)

def compatible (s t : Cursor) (cs : List Slot) : Bool :=
  compatibleWith s t fun _ p => !cs.contains p

theorem compatible_iff {cs : List Slot} : compatible s t cs = true ↔
    (∀ a ∈ t.allocators, a ∈ s.allocators) ∧
    (∀ ⦃c a⦄, (c,a) ∈ s.links → (c,a) ∉ t.links → a ∉ cs) := by
  simp [compatible,compatibleWith_iff]

theorem compatible_join {cs : List Slot} (pass : compatible s t cs = true) :
    (∀ a, a ∈ (join t s).allocators ↔ a ∈ t.allocators) ∧
    (∀ e ∈ s.links, e ∈ (join t s).links) :=
  compatibleWith_join pass

end SHITalgebra.E.Dep.Flow
