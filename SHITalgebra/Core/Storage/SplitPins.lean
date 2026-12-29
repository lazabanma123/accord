import SHITalgebra.Core.Storage.ViewPins

/-! 独占分段只借用一个根块。段内权限交给 SharedView 和 Split，
外层分配计划沿用 ViewPins 的保护，另在本块内自动保护来源槽。 -/
namespace SHITalgebra.Storage.SplitPins

open Owner hiding check run
open Split (Event Pieces)

variable {env : Env} {f : ViewPins.Frame env} {st out : State} {x : Name}
  {ps : Pieces} {body : SharedView.Code} {plan : Protection.Code}
  {events : List Event} {s : Slot} {b : Block}

-- 局部名字不可覆盖外层所有者或借用名。同层重名和已暂停的名字由视图检查器处理。
def fresh (f : ViewPins.Frame env) : SharedView.Code → Bool
  | .skip | .access .. => true
  | .seq a b => fresh f a && fresh f b
  | .share _ y _ _ c => f.owner.loans.available y && env y == none && fresh f c
  | .split _ parts c =>
    parts.all (fun p => p.1.all fun y => f.owner.loans.available y && env y == none) && fresh f c

def writable (f : ViewPins.Frame env) (x : Name) :=
  let r := f.owner.loans.root x
  (f.owner.loans.gate r).allows r x .excl

-- 子段只发出字节事件。存储计划只能使用受保护的分配器操作。
def check (f : ViewPins.Frame env) (st : State) (x : Name) (ps : Pieces)
    (body : SharedView.Code) (plan : Protection.Code) : Option (List Event × State) := do
  let s ← env (f.owner.loans.root x)
  let code := SharedView.Code.split x ps body
  guard (writable f x && fresh f code && Independent.separated st)
  let trace ← SharedView.compile (SharedView.start x (st.block s)) code
  let last ← ViewPins.check f st (.scope s plan)
  return (trace,last)

theorem check_iff :
    check f st x ps body plan = some (events,out) ↔
    ∃ s, env (f.owner.loans.root x) = some s ∧ writable f x = true ∧
      fresh f (.split x ps body) = true ∧ Independent.separated st = true ∧
      SharedView.compile (SharedView.start x (st.block s)) (.split x ps body) = some events ∧
      ViewPins.check f st (.scope s plan) = some out := by
  cases e : env (f.owner.loans.root x) with
  | none => simp [check,e]
  | some s =>
    cases w : writable f x <;> cases n : fresh f (.split x ps body) <;>
      cases d : Independent.separated st <;>
      simp [check,e,w,n,d,guard,failure,Option.bind_eq_some_iff]

theorem shared_denied {y : Name} {g : ViewPins.Frame env} {lo hi : Nat}
    (entry : ViewPins.slice f st x y lo hi = some g)
    {z : Name} (same : g.owner.loans.root z = f.owner.loans.root x) :
    check g st z ps body plan = none := by
  have blocked := ViewPins.frozen entry same 0
  have no : writable g z = false := by simpa [writable,Borrow.authorize] using blocked
  simp [check,no,guard,failure]

-- 任意深度的混合读写都能追溯到第一层的唯一具名段。匿名段没有入口。
theorem routed (built : SharedView.compile (SharedView.start x b)
    (.split x ps body) = some events) :
    ∃ inner, Split.enter (Split.single x b) x ps = some inner ∧
      inner x = .suspended ∧ Split.Exclusive inner ∧
      ∀ ev ∈ events, ∃ z, Split.Can inner z ev.addr ∧ z ≠ x ∧
        Split.route b.base ev.addr ps = some z ∧
        ∀ w, Split.Can inner w ev.addr → z = w := by
  obtain ⟨inner,entry,compiled⟩ := Option.bind_eq_some_iff.mp built
  change Split.enter (Split.single x b) x ps = some inner at entry
  obtain ⟨p,active,off,_,spec⟩ := Split.enter_spec entry
  simp [Split.single,put] at active
  subst p
  have unique := Split.enter_exclusive (Split.single_exclusive _ _) entry
  refine ⟨inner,entry,off,unique,?_⟩
  intro ev mem
  have allowed := SharedView.confined compiled ev mem
  have path : ∃ z, Split.Can inner z ev.addr := by
    unfold SharedView.Allowed at allowed
    split at allowed <;>
      simpa [SharedView.Readable,SharedView.Writable,SharedView.start] using allowed
  obtain ⟨z,can⟩ := path
  have ne : z ≠ x := by
    rintro rfl
    obtain ⟨_,h,_⟩ := can
    rw [off] at h
    contradiction
  refine ⟨z,can,ne,?_,fun _ other => unique can other⟩
  rcases (spec z ev.addr).mp can with ⟨_,r,prior,_⟩ | ⟨_,route⟩
  · simp [Split.single,put,ne] at prior
  · exact route

-- 保护只按根槽添加一次，与分段数、长度和是否发生访问无关。
theorem every_prefix {part : List Proposal}
    (cover : Covers st) (valid : Valid st) (ok : ViewPins.OK st f)
    (pass : check f st x ps body plan = some (events,out))
    (pre : part <+: Protection.erase plan) :
    ∃ s mid, env (f.owner.loans.root x) = some s ∧ run st part = some mid ∧
      Valid mid ∧ Partition.Separate mid ∧ ViewPins.OK mid f ∧
      Impact.Held (s :: f.owner.pins) st.block mid := by
  obtain ⟨slot,bind,_,_,sep,_,scope⟩ := check_iff.mp pass
  obtain ⟨mid,ran,safe,views,_⟩ :=
    ViewPins.every_prefix ok cover valid scope (part := part) pre
  have protectedPlan : Protection.check (slot :: f.owner.pins) st plan = some out := by
    simpa only [ViewPins.check,LoanPins.check,List.append_nil,Protection.check] using scope
  obtain ⟨u,eq,_,kept⟩ := Protection.all_prefix cover valid protectedPlan pre
  obtain ⟨v,eq',apart⟩ := Independent.separate_prefix cover valid
    ((Independent.separated_iff cover).mp sep) protectedPlan pre
  rw [ran] at eq eq'
  cases eq
  cases eq'
  exact ⟨slot,mid,bind,ran,safe,apart,views,kept⟩

-- 同一中间状态中同时验证所有字节事件。不同段的事件不能命中同一地址，
-- 也不能访问不同活槽的字节。所有分段共用入口的块和底层实例。
theorem sound {part : List Proposal}
    (cover : Covers st) (valid : Valid st) (ok : ViewPins.OK st f)
    (pass : check f st x ps body plan = some (events,out))
    (pre : part <+: Protection.erase plan) :
    ∃ s mid inner, env (f.owner.loans.root x) = some s ∧ run st part = some mid ∧
      mid.table.live s = true ∧ mid.block s = st.block s ∧
      Split.enter (Split.single x (st.block s)) x ps = some inner ∧
      inner x = .suspended ∧ Split.Exclusive inner ∧
      ∀ ev ∈ events, Split.Contains (st.block s) ev.addr ∧
        mid.memory ev.addr = some (st.block s).backing ∧
        (∀ t, s ≠ t → mid.table.live t = true → ¬ Split.Contains (mid.block t) ev.addr) ∧
        ∃ z, Split.Can inner z ev.addr ∧ z ≠ x ∧
          Split.route (st.block s).base ev.addr ps = some z ∧
          ∀ w, Split.Can inner w ev.addr → z = w := by
  obtain ⟨s,mid,bind,ran,_,apart,_,held⟩ := every_prefix cover valid ok pass pre
  obtain ⟨t,eq,_,_,_,built,_⟩ := check_iff.mp pass
  rw [bind] at eq
  cases eq
  obtain ⟨inner,entry,off,unique,paths⟩ := routed built
  obtain ⟨live,same,backing⟩ := held s List.mem_cons_self
  refine ⟨s,mid,inner,bind,ran,live,same,entry,off,unique,?_⟩
  intro ev mem
  obtain ⟨inside,addr⟩ := SharedView.backed backing built ev mem
  refine ⟨inside,addr,?_,paths ev mem⟩
  intro t ne on
  have disjoint := apart s t ne live on
  rw [same] at disjoint
  unfold Split.Contains at inside ⊢
  have outside := disjoint (ev.addr - (st.block s).base) (by omega)
  rwa [Nat.add_sub_of_le inside.1] at outside

-- 段名留在局部视图检查器内。结束后返回外层权限和实际出口。
theorem resume (cover : Covers st) (valid : Valid st) (ok : ViewPins.OK st f)
    (pass : check f st x ps body plan = some (events,out)) :
    writable f x = true ∧ ViewPins.check f st plan = some out ∧
    Covers out ∧ Valid out ∧ Partition.Separate out ∧ ViewPins.OK out f := by
  obtain ⟨_,_,writer,_,_,_,scope⟩ := check_iff.mp pass
  have plain : ViewPins.check f st plan = some out := (Protection.scope_iff.mp scope).1
  have ran := Protection.replay plain
  obtain ⟨_,mid,_,same,safe,apart,views,_⟩ :=
    every_prefix cover valid ok pass (List.prefix_refl _)
  rw [ran] at same
  cases same
  exact ⟨writer,plain,(run_sound cover valid ran).1,safe,apart,views⟩

-- 一段转借为共享时，其他段仍可执行。任意事件前缀都保留共享来源段的字节。
theorem shared_stable {y z : Name} {lo hi : Nat} {part : List Event}
    (pass : check f st x ps (.share y z lo hi body) plan = some (events,out))
    (pre : part <+: events) (initial : Split.Bytes) :
    ∃ s inner r, env (f.owner.loans.root x) = some s ∧
      Split.enter (Split.single x (st.block s)) x ps = some inner ∧
      inner y = .active r ∧
      ∀ a, Split.Contains r a → (part.foldl Split.apply initial).data a = initial.data a := by
  obtain ⟨s,bind,_,_,_,built,_⟩ := check_iff.mp pass
  obtain ⟨inner,entry,shared⟩ := Option.bind_eq_some_iff.mp built
  let ctx := SharedView.start x (st.block s)
  let localCtx := {ctx with writers := inner}
  have ok : SharedView.OK localCtx := SharedView.split_ok (SharedView.start_ok _ _) entry
  change SharedView.compile localCtx (.share y z lo hi body) = some events at shared
  obtain ⟨_,borrow,_⟩ := Option.bind_eq_some_iff.mp shared
  obtain ⟨r,src,_⟩ := SharedView.share_iff.mp borrow
  have active : inner y = .active r := by
    cases h : inner y <;> simp [SharedView.source,localCtx,ctx,SharedView.start,h] at src
    rw [src]
  exact ⟨s,inner,r,bind,entry,active,fun _ inside =>
    SharedView.stable_prefix ok src shared pre inside initial⟩

end SHITalgebra.Storage.SplitPins
