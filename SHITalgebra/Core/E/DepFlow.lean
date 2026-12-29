import SHITalgebra.Core.E.DepRenew

/-! 带创建来源的结构化片段。顺序组合只传递当前 Cursor，分支各自从同一入口出发。
合并后的边覆盖任一分支的责任，分配器资格则须两臂都提供。 -/
namespace SHITalgebra.E.Dep.Flow
open Owner
open Renew (Cursor Cmd OK LiveThrough)
open Bundle (Valid)

inductive Code where
  | block (ops : List Cmd)
  | seq (a b : Code)
  | branch (a b : Code)
  | loop (body : Code)

def Code.program : Code → Program
  | .block ops => .block (ops.map Cmd.instr)
  | .seq a b => .seq a.program b.program
  | .branch a b => .branch a.program b.program
  | .loop body => .loop body.program

def Code.plan : Code → Plan
  | .block ops => .block (ops.map Cmd.instr)
  | .seq a b => .seq a.plan b.plan
  | .branch a b => .branch a.plan b.plan
  | .loop body => .loop body.plan

-- 重复合并同一依赖仍只表示一个义务。
def join (l r : Cursor) : Cursor :=
  ⟨l.frame,(l.links ++ r.links).eraseDups,
    l.allocators.filter fun x => r.allocators.contains x⟩

-- 回边比较资源义务的集合。分支遍历顺序可能改变列表顺序。
def sameSet [BEq α] (a b : List α) : Bool :=
  a.all b.contains && b.all a.contains

theorem sameSet_iff [BEq α] [LawfulBEq α] {a b : List α} :
    sameSet a b = true ↔ ∀ x, x ∈ a ↔ x ∈ b := by
  simp only [sameSet,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨l,r⟩ x => ⟨l x,r x⟩,fun h => ⟨fun x => (h x).mp,fun x => (h x).mpr⟩⟩

def Balanced (s u : Cursor) : Prop :=
  s.frame = u.frame ∧ (∀ e, e ∈ s.links ↔ e ∈ u.links) ∧
    ∀ x, x ∈ s.allocators ↔ x ∈ u.allocators

def stable (s u : Cursor) (body : Code) :=
  same s.frame u.frame (names body.program) &&
    (sameSet s.links u.links && sameSet s.allocators u.allocators)

def build (s : Cursor) : Code → Option Cursor
  | .block ops => Renew.run s ops
  | .seq a b => do
    let m ← build s a
    build m b
  | .branch a b => do
    let l ← build s a
    let r ← build s b
    if same l.frame r.frame (names a.program ++ names b.program) then some (join l r) else none
  | .loop body => do
    let out ← build s body
    if stable s out body then some s else none

variable {s u v l r : Cursor} {a b p : Code} {x y : Slot} {h k : Heap}
  {xs ys : List Instr} {full : Bool}

theorem links_iff : (x,y) ∈ (join l r).links ↔ (x,y) ∈ l.links ∨ (x,y) ∈ r.links := by
  simp [join]

theorem providers_iff : x ∈ (join l r).allocators ↔ x ∈ l.allocators ∧ x ∈ r.allocators := by
  simp [join]

theorem join_ok (left : OK l) (right : OK r) (eq : l.frame = r.frame) : OK (join l r) := by
  constructor
  · intro c parent edge
    change l.frame.table.live c = true
    rcases links_iff.mp edge with one | two
    · exact left.current one
    · rw [eq]; exact right.current two
  · intro c parent edge live
    change l.frame.table.live parent = true
    rcases links_iff.mp edge with one | two
    · exact left.valid one live
    · rw [eq]; exact right.valid two (right.current two)
  · exact fun i mem => left.providers i (providers_iff.mp mem).1

theorem seq_iff : build s (.seq a b) = some u ↔
    ∃ m, build s a = some m ∧ build m b = some u := by
  rw [build]; exact Option.bind_eq_some_iff

theorem stable_iff (base : E.build s.frame p.program = some (u.frame,p.plan)) :
    stable s u p = true ↔ Balanced s u := by
  simp only [stable,Bool.and_eq_true,sameSet_iff,unchanged (E.verified base).1,Balanced]

theorem verified (initial : OK s) (ok : build s p = some u) :
    OK u ∧ E.build s.frame p.program = some (u.frame,p.plan) := by
  induction p generalizing s u with
  | block ops =>
    obtain ⟨step,good⟩ := Renew.advanced (xs := ops) initial ok
    exact ⟨good,by simp [Code.program,Code.plan,E.build,step]⟩
  | seq a b ih jh =>
    obtain ⟨_,one,two⟩ := seq_iff.mp ok
    obtain ⟨mid,first⟩ := ih initial one
    obtain ⟨last,second⟩ := jh mid two
    exact ⟨last,by simp [Code.program,Code.plan,E.build,first,second]⟩
  | branch a b ih jh =>
    rw [build] at ok
    obtain ⟨l,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,two,eq⟩ := Option.bind_eq_some_iff.mp more
    split at eq
    case isFalse => contradiction
    rename_i agree
    cases eq
    obtain ⟨left,first⟩ := ih initial one
    obtain ⟨right,second⟩ := jh initial two
    have aligned := (same_iff (E.verified first).1 (E.verified second).1).mp agree
    exact ⟨join_ok left right aligned,by simp [Code.program,Code.plan,E.build,first,second,agree,join]⟩
  | loop body ih =>
    rw [build] at ok
    obtain ⟨v,one,eq⟩ := Option.bind_eq_some_iff.mp ok
    split at eq
    case isFalse => contradiction
    rename_i agree
    cases eq
    have base := (ih initial one).2
    have aligned := ((stable_iff base).mp agree).1
    rw [← aligned] at base
    exact ⟨initial,by simp [Code.program,Code.plan,E.build,base,same]⟩

theorem loop_iff (initial : OK s) : build s (.loop p) = some u ↔
    u = s ∧ ∃ v, build s p = some v ∧ Balanced s v := by
  constructor
  · intro ok
    rw [build] at ok
    obtain ⟨v,one,eq⟩ := Option.bind_eq_some_iff.mp ok
    split at eq
    · rename_i agree
      exact ⟨(Option.some.inj eq).symm,v,one,(stable_iff (verified initial one).2).mp agree⟩
    · contradiction
  · rintro ⟨rfl,v,one,balanced⟩
    simp [build,one,(stable_iff (verified initial one).2).mpr balanced]

theorem branch_iff (initial : OK s) : build s (.branch a b) = some u ↔
    ∃ l r, build s a = some l ∧ build s b = some r ∧ l.frame = r.frame ∧ u = join l r := by
  constructor
  · intro ok
    rw [build] at ok
    obtain ⟨l,one,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,two,eq⟩ := Option.bind_eq_some_iff.mp more
    split at eq
    · rename_i agree
      exact ⟨l,r,one,two,(same_iff (E.verified (verified initial one).2).1
        (E.verified (verified initial two).2).1).mp agree,(Option.some.inj eq).symm⟩
    · contradiction
  · rintro ⟨l,r,one,two,eq,rfl⟩
    simp [build,one,two,eq,same]

-- 依赖连续性只需要指令与检查表。参考堆另行验证执行结果。
structure Continuity (s u : Cursor) (xs : List Instr) : Prop where
  advance : s.frame.advance xs = some u.frame
  kept : ∀ ⦃c p⦄, (c,p) ∈ s.links → LiveThrough s.frame.env s.frame.table c xs →
    (c,p) ∈ u.links ∧ LiveThrough s.frame.env s.frame.table p xs

theorem Continuity.append (first : Continuity s u xs) (next : Continuity u v ys) :
    Continuity s v (xs ++ ys) := by
  refine ⟨Target.cat first.advance next.advance,?_⟩
  intro c parent edge keep
  have step := Frame.advance_iff.mp first.advance
  obtain ⟨left,right⟩ := (LiveThrough.append_iff step).mp keep
  obtain ⟨carry,before⟩ := first.kept edge left
  obtain ⟨out,after⟩ := next.kept carry right
  exact ⟨out,(LiveThrough.append_iff step).mpr ⟨before,after⟩⟩

theorem block_continuity {ops : List Cmd} (initial : OK s) (pass : Renew.run s ops = some u) :
    Continuity s u (ops.map Cmd.instr) := by
  refine ⟨(Renew.advanced initial pass).1,?_⟩
  intro c parent edge keep
  obtain ⟨last,alive⟩ := ((Renew.stays_iff_liveThrough pass).mpr keep).carries pass edge
  exact ⟨last,(Renew.stays_iff_liveThrough pass).mp alive⟩

structure Result (s u : Cursor) (h k : Heap) (xs : List Instr) : Prop extends Continuity s u xs where
  ran : evalWith Heap.step s.frame.env h xs = some (u.frame.env,k)
  proj : project k = u.frame.table
  safe : NoFuture k
  good : OK u

theorem Result.append (first : Result s u h k xs) {last : Heap} (next : Result u v k last ys) :
    Result s v h last (xs ++ ys) :=
  ⟨first.toContinuity.append next.toContinuity,by rw [eval_append,first.ran]; exact next.ran,
    next.proj,next.safe,next.good⟩

theorem Result.widen (one : Result s u h k xs) (good : OK v) (eq : u.frame = v.frame)
    (cover : ∀ ⦃c p⦄, (c,p) ∈ u.links → (c,p) ∈ v.links) : Result s v h k xs := by
  refine ⟨⟨by rw [← eq]; exact one.advance,?_⟩,by rw [← eq]; exact one.ran,
    by rw [← eq]; exact one.proj,one.safe,good⟩
  intro c p edge keep
  obtain ⟨carry,alive⟩ := one.kept edge keep
  exact ⟨cover carry,alive⟩

theorem linear {ops : List Cmd} (initial : OK s) (ok : Renew.run s ops = some u)
    (wf : NoFuture h) (entry : project h = s.frame.table) :
    ∃ k, Result s u h k (ops.map Cmd.instr) := by
  obtain ⟨k,ran,proj,safe,_⟩ := Renew.sound initial ok wf entry
  exact ⟨k,block_continuity initial ok,ran,proj,safe,(Renew.advanced initial ok).2⟩

def Safe (s u : Cursor) (plan : Plan) : Prop :=
  ∀ ⦃h xs full⦄, NoFuture h → project h = s.frame.table → Observe plan xs full →
    ∃ m k, Result s m h k xs ∧ (full = true → m = u)

theorem Safe.widen {q : Plan} (one : Safe s u q) (good : OK v) (eq : u.frame = v.frame)
    (cover : ∀ ⦃c p⦄, (c,p) ∈ u.links → (c,p) ∈ v.links) : Safe s v q := by
  intro heap ops done wf entry seen
  obtain ⟨m,last,result,post⟩ := one wf entry seen
  cases done
  · exact ⟨m,last,result,by simp⟩
  · have h := post rfl
    subst m
    exact ⟨v,last,result.widen good eq cover,fun _ => rfl⟩

-- 归纳的是有限观察。每轮传递实际堆，只有静态入口重复使用。
theorem Safe.loop {q : Plan} (body : Safe s s q) (initial : OK s) : Safe s s (.loop q) := by
  intro heap ops done wf entry seen
  generalize eq : Plan.loop q = current at seen
  induction seen generalizing heap <;> cases eq
  · exact ⟨s,heap,⟨⟨Frame.advance_iff.mpr rfl,fun _ _ edge _ => ⟨edge,trivial⟩⟩,rfl,entry,wf,initial⟩,fun _ => rfl⟩
  · apply body wf entry; assumption
  · rename_i step _ _ ih
    obtain ⟨mid,k,ran,post⟩ := body wf entry step
    have aligned := post rfl
    subst mid
    obtain ⟨out,last,next,endAt⟩ := ih ran.safe ran.proj rfl
    exact ⟨out,last,ran.append next,endAt⟩

theorem Safe.seq {q w : Plan} (one : Safe s u q) (two : Safe u v w) :
    Safe s v (.seq q w) := by
  intro heap trace done wf entry seen
  cases seen with
  | first pre =>
    obtain ⟨_,_,ran,_⟩ := one wf entry pre
    exact ⟨_,_,ran,by simp⟩
  | next first rest =>
    obtain ⟨mid,_,ran,post⟩ := one wf entry first
    have aligned := post rfl
    subst mid
    obtain ⟨last,k,finish,exit⟩ := two ran.safe ran.proj rest
    exact ⟨last,k,ran.append finish,exit⟩

theorem Safe.branch {q w : Plan} (one : Safe s l q) (two : Safe s r w)
    (good : OK (join l r)) (eq : l.frame = r.frame) :
    Safe s (join l r) (.branch q w) := by
  intro heap trace done wf entry seen
  cases seen with
  | left obs => exact (one.widen good rfl
      (fun _ _ e => links_iff.mpr (.inl e))) wf entry obs
  | right obs => exact (two.widen good eq.symm
      (fun _ _ e => links_iff.mpr (.inr e))) wf entry obs

theorem sound (initial : OK s) (ok : build s p = some u) : Safe s u p.plan := by
  induction p generalizing s u with
  | block ops =>
    intro heap trace done wf entry seen
    rw [Code.plan] at seen
    rw [build] at ok
    cases seen with
    | done =>
      obtain ⟨last,ran⟩ := linear initial ok wf entry
      exact ⟨u,last,ran,fun _ => rfl⟩
    | cut pre =>
      obtain ⟨part,⟨tail,eq⟩,rfl⟩ := List.prefix_map_iff.mp pre
      rw [← eq,Renew.run_append] at ok
      obtain ⟨m,first,_⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨last,ran⟩ := linear initial first wf entry
      exact ⟨m,last,ran,by simp⟩
  | seq a b ih jh =>
    obtain ⟨m,one,two⟩ := seq_iff.mp ok
    exact (ih initial one).seq (jh (verified initial one).1 two)
  | branch a b ih jh =>
    obtain ⟨l,r,one,two,eq,rfl⟩ := (branch_iff initial).mp ok
    exact (ih initial one).branch (jh initial two) (verified initial ok).1 eq
  | loop body ih =>
    obtain ⟨rfl,v,pass,eq,edges,_⟩ := (loop_iff initial).mp ok
    have round := (ih initial pass).widen initial eq.symm (fun _ _ e => (edges _).mpr e)
    exact round.loop initial

private theorem empty_observe (p : Code) : Observe p.plan [] false := by
  induction p with
  | block => exact .cut List.nil_prefix
  | seq _ _ ih _ => exact .first ih
  | branch _ _ ih _ => exact .left ih
  | loop _ ih => exact .inside ih

private theorem loop_cut {q : Plan} (start : Observe q [] false)
    (short : ∀ ⦃xs ys done⦄, Observe q xs done → ys <+: xs → Observe q ys false)
    (seen : Observe (.loop q) xs full) (pre : ys <+: xs) : Observe (.loop q) ys false := by
  generalize eq : Plan.loop q = current at seen
  induction seen generalizing ys <;> cases eq
  · simp at pre
    subst ys
    exact .inside start
  · rename_i step _
    exact .inside (short step pre)
  · rename_i front rest _ one _ _ ih
    rcases List.prefix_or_prefix_of_prefix pre (List.prefix_append front rest) with h | ⟨tail,rfl⟩
    · exact .inside (short one h)
    · exact .again one (ih ((List.prefix_append_right_inj front).mp pre) rfl)

-- 任意有限观察仍可在内部截断，不要求执行必须走到下一个汇合点。
theorem cut (seen : Observe p.plan xs full) (pre : ys <+: xs) :
    Observe p.plan ys false := by
  induction p generalizing xs ys full with
  | block ops =>
    rw [Code.plan] at seen ⊢
    cases seen with
    | done => exact .cut pre
    | cut short => exact .cut (pre.trans short)
  | branch a b ih jh =>
    rw [Code.plan] at seen ⊢
    cases seen with
    | left obs => exact .left (ih obs pre)
    | right obs => exact .right (jh obs pre)
  | seq a b ih jh =>
    rw [Code.plan] at seen ⊢
    cases seen with
    | first obs => exact .first (ih obs pre)
    | @next _ _ front rest _ one two =>
      rcases List.prefix_or_prefix_of_prefix pre (List.prefix_append front rest) with h | ⟨tail,rfl⟩
      · exact .first (ih one h)
      · exact .next one (jh two ((List.prefix_append_right_inj front).mp pre))
  | loop body ih =>
    exact loop_cut (empty_observe body) (fun _ _ _ => ih) seen pre

theorem prefix_sound (initial : OK s) (ok : build s p = some u)
    (wf : NoFuture h) (entry : project h = s.frame.table)
    (seen : Observe p.plan xs full) (pre : ys <+: xs) :
    ∃ m k, Result s m h k ys ∧ Valid m.links (project k) := by
  obtain ⟨m,k,res,_⟩ := sound initial ok wf entry (cut seen pre)
  exact ⟨m,k,res,res.proj.symm ▸ res.good.valid⟩

def emptyState : Cursor := ⟨Frame.start,[],[]⟩

theorem empty_ok : OK emptyState := by
  constructor <;> simp [emptyState,Bundle.Valid]

def check (p : Code) : Option Plan := do
  let out ← build emptyState p
  if same Frame.start out.frame (names p.program) then some p.plan else none

theorem checked {q : Plan} (ok : check p = some q) :
    E.Program.check p.program = some q ∧ ∃ u, build emptyState p = some u ∧
      u.frame = Frame.start ∧ u.links = [] ∧ u.allocators = [] := by
  obtain ⟨out,pass,eq⟩ := Option.bind_eq_some_iff.mp ok
  split at eq
  case isFalse => contradiction
  rename_i agree
  cases eq
  obtain ⟨good,base⟩ := verified empty_ok pass
  have aligned := (unchanged (E.verified base).1).mp agree
  refine ⟨E.Program.check_iff.mpr (by rw [← aligned] at base; exact base),out,pass,aligned.symm,?_,?_⟩
  · cases hit : out.links with
    | nil => rfl
    | cons pair tail =>
      obtain ⟨c,p⟩ := pair
      have live := good.current (c := c) (p := p) (by rw [hit]; simp)
      rw [← aligned] at live
      contradiction
  · cases hit : out.allocators with
    | nil => rfl
    | cons x tail =>
      have live := good.providers x (by rw [hit]; simp)
      rw [← aligned] at live
      contradiction

theorem closed {q : Plan} (ok : check p = some q) (seen : Observe q xs true) :
    Owner.ClosedRun xs :=
  E.Program.closed (checked ok).1 seen


-- 将已有的带返回值调用接到任意多个后续分支。E 检查整个程序的出口，
-- collect 检查实际生成的调用及其直线后段，只有 out 进入下一次 build。
open Renew (Input PlanAtJoin)

def link (a : Input) (p : Code) : Option PlanAtJoin := do
  let .seq first _ ← E.Program.check (.seq a.program p.program) | none
  let (q,out) ← Renew.collect a first
  let _ ← build out p
  return q

variable {source : Input} {q : PlanAtJoin}

private theorem shape {f g : State} {plan : Plan}
    (base : E.build f p.program = some (g,plan)) : plan = p.plan := by
  induction p generalizing f g plan with
  | block ops =>
    rw [Code.program,E.build] at base
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp base
    cases eq
    rfl
  | seq a b ih jh =>
    rw [Code.program,E.build] at base
    obtain ⟨⟨_,_⟩,one,more⟩ := Option.bind_eq_some_iff.mp base
    obtain ⟨⟨_,_⟩,two,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [ih one,jh two]; rfl
  | branch a b ih jh =>
    rw [Code.program,E.build] at base
    obtain ⟨⟨_,_⟩,one,more⟩ := Option.bind_eq_some_iff.mp base
    obtain ⟨⟨_,_⟩,two,eq⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at eq
    split at eq
    · cases eq; rw [ih one,jh two]; rfl
    · contradiction
  | loop body ih =>
    rw [Code.program,E.build] at base
    obtain ⟨⟨u,c⟩,one,eq⟩ := Option.bind_eq_some_iff.mp base
    change (if same f u (names body.program) then some (f,.loop c) else none) = some (g,plan) at eq
    split at eq
    · cases eq; rw [ih one]; rfl
    · contradiction

theorem linked (ok : link source p = some q) :
    E.Program.check (.seq source.program p.program) = some (.seq q.body.plan p.plan) ∧
    q.body.tail = source.tail.map Cmd.instr ∧ OK q.start ∧
    (∃ left right, source.head.SeparateSources left right ∧
      Join.prepare left right q.body = some q.start.frame ∧
      Join.inspect left right (Renew.headOnly q.body) = some q.start.links) ∧
    ∃ m u, Renew.run q.start source.tail = some m ∧ build m p = some u := by
  obtain ⟨plan,base,more⟩ := Option.bind_eq_some_iff.mp ok
  split at more
  case h_2 => contradiction
  obtain ⟨⟨_,m⟩,data,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨u,pass,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have whole := E.Program.check_iff.mp base
  rw [E.build] at whole
  obtain ⟨⟨_,_⟩,first,rest⟩ := Option.bind_eq_some_iff.mp whole
  obtain ⟨⟨_,_⟩,second,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨align,tail,⟨l,r,_,src,pre,merged⟩,good,ran⟩ := Renew.collected first data
  rw [align,shape second] at base
  refine ⟨base,tail,good,⟨l.links,r.links,src,pre,?_⟩,m,u,ran,pass⟩
  have same : Join.prepare l.links r.links (Renew.headOnly q.body) = some q.start.frame := pre
  have edges := congrArg Cursor.links merged
  unfold Join.inspect
  simp only [same,edges]
  rfl

-- 后一段可以停在任一指令后。若走完，结果正是后段的静态出口。
-- first 的责任若跨过两次汇合仍是同一子实例，则父槽也始终存活。
theorem handoff {front branch : List Instr} (ok : link source p = some q)
    (init : Observe q.body.init front true)
    (arm : Observe (.branch q.body.yes q.body.no) branch true)
    (seen : Observe p.plan xs full) :
    ∃ heap mid out k, Owner.run (front ++ branch) = some (q.start.frame.env,heap) ∧
      Renew.run q.start source.tail = some mid ∧
      Result q.start out heap k (q.body.tail ++ xs) ∧
      Owner.run ((front ++ branch) ++ (q.body.tail ++ xs)) = some (out.frame.env,k) ∧
      (full = true → build mid p = some out) := by
  obtain ⟨_,tail,good,⟨_,_,_,pre,_⟩,mid,u,ran,pass⟩ := linked ok
  obtain ⟨heap,first,entry,wf⟩ := Renew.prepared pre init arm
  obtain ⟨before,one⟩ := linear good ran wf entry
  obtain ⟨out,k,two,last⟩ := sound one.good pass one.safe one.proj seen
  have both := one.append two
  rw [tail]
  refine ⟨heap,mid,out,k,first,ran,both,?_,fun done => (last done).symm ▸ pass⟩
  unfold Owner.run at first ⊢
  rw [eval_append,first]
  exact both.ran

theorem link_closed (ok : link source p = some q)
    (seen : Observe (.seq q.body.plan p.plan) xs true) :
    Owner.ClosedRun xs :=
  E.Program.closed (linked ok).1 seen

end SHITalgebra.E.Dep.Flow
