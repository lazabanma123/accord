import SHITalgebra.Derived.Call.SameReturn

/-! 在同一调用者资源表上，顺序合并原实例归还契约的可写槽集合。
只考虑入口活槽。列表保留调用顺序，集合只描述允许改变的范围。 -/
namespace SHITalgebra.Owner.WriteSet
open SameReturn (Layout Returned link)
open RecursiveCall (Site)

-- 调用方从布局和实参取得一个槽号。执行与证明均不参与计算可写集合。
-- execute 只记录正常返回的出口，未返回的递归前缀不产生出口。
structure Action where
  layout : Layout
  site : Site
  execute : Frame [] → Borrow.Loans → Heap → Option Heap
  sound : ∀ {f l h k s}, NoFuture h → project h = f.table →
    link layout f l site = some s → execute f l h = some k → Returned f site s h k

def direct (w : Summary.Layout) (x : Name) (input : Frame []) (body : Nested.Program)
    (p : Site) (cs : Nested.Schedule) : Option Action :=
  match built : SameReturn.compile w x input body with
  | none => none
  | some (q,plan) => some {
      layout := .fixed x q
      site := p
      execute := fun f _ h =>
        (evalWith Heap.step f.env h (SameReturn.directCode plan cs body.ret x)).map Prod.snd
      sound := by
        intro f l h k s wf entry passed ran
        obtain ⟨out,runAt,ok⟩ := SameReturn.direct wf entry built passed cs
        simp [runAt] at ran
        exact ran ▸ ok }

def recursive {n : Nat} (g : Recursion.Group n) (j : Fin n) (p : Site)
    (bits : List Bool) : Option Action :=
  if checked : RecursiveArg.checkGroup g = true then some {
    layout := .isolated
    site := p
    execute := fun f l h => do
      let .returned out ← RecursiveCall.invoke g j f h l p bits | none
      return out.heap
    sound := by
      intro f l h k s wf entry passed ran
      cases result : RecursiveCall.invoke g j f h l p bits with
      | none => simp [result] at ran
      | some out =>
        cases out with
        | paused => simp [result] at ran
        | returned arg =>
          simp [result] at ran
          exact ran ▸ (SameReturn.recursive wf entry checked passed result).2 }
  else none

def targets (f : Frame []) (l : Borrow.Loans) : List Action → Option (List Slot)
  | [] => some []
  | a :: rest => do
    let s ← link a.layout f l a.site
    let tail ← targets f l rest
    return s :: tail

def writes (f : Frame []) (l : Borrow.Loans) (xs : List Action) :=
  (targets f l xs).map List.eraseDups

def run (f : Frame []) (l : Borrow.Loans) (h : Heap) : List Action → Option Heap
  | [] => some h
  | a :: rest => do
    let next ← a.execute f l h
    run f l next rest

variable {f : Frame []} {l : Borrow.Loans} {h mid k : Heap} {xs ys : List Action}
  {aslots bslots slots : List Slot} {s : Slot}

-- 分别通过检查的两段在同一张入口表上串接，可写范围恰为两段范围的并集。
theorem union (a : writes f l xs = some aslots) (b : writes f l ys = some bslots) :
    ∃ combined, writes f l (xs ++ ys) = some combined ∧
      ∀ r, r ∈ combined ↔ r ∈ aslots ∨ r ∈ bslots := by
  obtain ⟨left,one,rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨right,two,rfl⟩ := Option.map_eq_some_iff.mp b
  have app : targets f l (xs ++ ys) = some (left ++ right) := by
    clear a b
    induction xs generalizing left with
    | nil => cases one; exact two
    | cons i rest ih =>
      obtain ⟨r,head,tail⟩ := Option.bind_eq_some_iff.mp one
      obtain ⟨rs,ok,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      simp [targets,head,ih rs ok]
  exact ⟨(left ++ right).eraseDups,by simp [writes,app],by simp⟩

-- 集合里只有入口已绑定的槽。未通过检查的调用不能被静默跳过。
theorem live (checked : writes f l xs = some slots) (mem : s ∈ slots) :
    f.table.live s = true := by
  obtain ⟨ts,ran,rfl⟩ := Option.map_eq_some_iff.mp checked
  rw [List.mem_eraseDups] at mem
  clear checked
  induction xs generalizing ts with
  | nil => cases ran; simp at mem
  | cons i rest ih =>
    obtain ⟨r,head,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨rs,ok,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rcases List.mem_cons.mp mem with rfl | later
    · have pass : RecursiveCall.prepare f l i.site = some s := by
        cases layout : i.layout with
        | isolated => simpa [layout,link] using head
        | fixed =>
          rw [layout] at head
          simp only [link] at head
          split at head <;> first | assumption | contradiction
      exact (f.owns.cover s).mpr ⟨i.site.name,(RecursiveCall.prepared pass).2.2⟩
    · exact ih rs ok later

-- 这里的边界只约束正常返回时的资源。空闲临时槽在执行中可以被复用。
structure Bound (f : Frame []) (slots : List Slot) (h k : Heap) : Prop where
  same : project k = f.table
  safe : NoFuture k
  identity : ∀ r, f.table.live r = true → k.epoch r = h.epoch r
  outside : ∀ r, f.table.live r = true → r ∉ slots → k.data r = h.data r

theorem single {p : Site} (ok : Returned f p s h k) : Bound f [s] h k := by
  refine ⟨ok.same,ok.safe,?_,?_⟩
  · intro r used
    by_cases eq : r = s
    · subst r; exact ok.identity
    obtain ⟨x,bound⟩ := (f.owns.cover r).mp used
    have ne : x ≠ p.name := by rintro rfl; rw [ok.bound] at bound; cases bound; contradiction
    exact (ok.other bound ne).1
  · intro r used out
    obtain ⟨x,bound⟩ := (f.owns.cover r).mp used
    have ne : x ≠ p.name := by
      intro same
      rw [same,ok.bound] at bound
      cases bound
      exact out (by simp)
    exact (ok.other bound ne).2

theorem Bound.compose (left : Bound f aslots h mid) (right : Bound f bslots mid k)
    (combined : ∀ r, r ∈ slots ↔ r ∈ aslots ∨ r ∈ bslots) : Bound f slots h k := by
  refine ⟨right.same,right.safe,fun r used =>
    (right.identity r used).trans (left.identity r used),?_⟩
  intro r used outside
  obtain ⟨a,b⟩ := not_or.mp (mt (combined r).mpr outside)
  exact (right.outside r used b).trans (left.outside r used a)

private theorem sequence (wf : NoFuture h) (entry : project h = f.table)
    (checked : targets f l xs = some slots) (ran : run f l h xs = some k) :
    Bound f slots h k := by
  induction xs generalizing slots h with
  | nil =>
    cases checked
    cases ran
    exact ⟨entry,wf,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | cons i rest ih =>
    obtain ⟨r,head,tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨rs,checkedRest,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨next,first,later⟩ := Option.bind_eq_some_iff.mp ran
    have one := single (i.sound wf entry head first)
    have others := ih one.safe one.same checkedRest later
    exact one.compose others (by simp)

theorem sound (wf : NoFuture h) (entry : project h = f.table)
    (checked : writes f l xs = some slots) (ran : run f l h xs = some k) :
    Bound f slots h k := by
  obtain ⟨ts,pass,rfl⟩ := Option.map_eq_some_iff.mp checked
  have ok := sequence wf entry pass ran
  exact ⟨ok.same,ok.safe,ok.identity,by simpa using ok.outside⟩

theorem Bound.changed (ok : Bound f slots h k) (used : f.table.live s = true)
    (changed : k.data s ≠ h.data s) : s ∈ slots := by
  by_cases mem : s ∈ slots
  · exact mem
  · exact (changed (ok.outside s used mem)).elim

-- 静态投影保持不变，后续直线代码仍从同一个入口表检查。
theorem Bound.continueWith (ok : Bound f slots h k)
    {tail : List Instr} {last : Frame []} (typed : f.advance tail = some last) :
    ∃ after, evalWith Heap.step f.env k tail = some (last.env,after) ∧
      project after = last.table ∧ OwnOK last.env (project after) ∧ NoFuture after :=
  SameReturn.continueFrom ok.same ok.safe typed

-- 后续调用即使没有返回，已经正常返回的前段仍受整段可写范围约束。
theorem prefix_bound (wf : NoFuture h) (entry : project h = f.table)
    (checked : writes f l (xs ++ ys) = some slots) (ran : run f l h xs = some mid) :
    Bound f slots h mid := by
  obtain ⟨allSlots,pass,rfl⟩ := Option.map_eq_some_iff.mp checked
  have part : ∃ ts, targets f l xs = some ts ∧ ∀ r ∈ ts, r ∈ allSlots := by
    clear checked ran
    induction xs generalizing allSlots with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons i rest ih =>
      rw [List.cons_append] at pass
      obtain ⟨s,head,next⟩ := Option.bind_eq_some_iff.mp pass
      obtain ⟨rs,tail,eq⟩ := Option.bind_eq_some_iff.mp next
      cases eq
      obtain ⟨ts,ok,sub⟩ := ih rs tail
      refine ⟨s :: ts,by simp [targets,head,ok],?_⟩
      intro r mem
      exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right (sub r))
  obtain ⟨ts,ok,sub⟩ := part
  have first := sequence wf entry ok ran
  exact ⟨first.same,first.safe,first.identity,fun r used absent =>
    first.outside r used fun mem => absent (List.mem_eraseDups.mpr (sub r mem))⟩

end SHITalgebra.Owner.WriteSet
