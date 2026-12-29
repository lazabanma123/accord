import SHITalgebra.Core.E.DepJoin

/-! 汇合后的直线指令带创建来源。只保留活实例的依赖和分配器资格。
参考堆的世代用于证明跨步连续性，不参与检查。 -/
namespace SHITalgebra.E.Dep.Renew
open Owner
open Creation (History Event Kind)
open Bundle (Links Valid)

inductive Cmd where
  | event (e : Event)
  | free (x : Name)

def Cmd.instr : Cmd → Instr
  | .event e => e.instr
  | .free x => .free x

structure Cursor where
  frame : State
  links : Links
  allocators : List Slot

def Cursor.book (s : Cursor) : History := {links := s.links,allocators := s.allocators}

structure OK (s : Cursor) : Prop where
  current : ∀ ⦃c p⦄, (c,p) ∈ s.links → s.frame.table.live c = true
  valid : Valid s.links s.frame.table
  providers : ∀ p ∈ s.allocators, s.frame.table.live p = true

-- 存活的子槽须保留任一分支可能要求的父槽。能被后段用于分配则须两臂都认可。
def merge (f : State) (l r : History) : Cursor :=
  ⟨f,Join.retain (l.links ++ r.links) f.table,
    l.allocators.filter fun p => r.allocators.contains p && f.table.live p⟩

variable {f : State} {l r : History} {s u v : Cursor} {i : Cmd} {c p : Slot}
  {xs ys : List Cmd} {h k : Heap}

theorem merge_ok (live : Valid (l.links ++ r.links) f.table) : OK (merge f l r) where
  current _ _ edge := (List.mem_filter.mp edge).2
  valid _ _ edge := live (List.mem_filter.mp edge).1
  providers p mem := by simp [merge] at mem; exact mem.2.2

theorem provider_iff : p ∈ (merge f l r).allocators ↔
    p ∈ l.allocators ∧ p ∈ r.allocators ∧ f.table.live p = true := by
  simp [merge]

def record (s : Cursor) : Cmd → Option History
  | .event e => s.book.record s.frame.env e
  | .free _ => some s.book

def step (s : Cursor) (i : Cmd) : Option Cursor := do
  let book ← record s i
  let next ← s.frame.advance [i.instr]
  guard (Bundle.valid book.links next.table)
  let kept := book.retain next.table
  return ⟨next,kept.links,kept.allocators⟩

def run (s : Cursor) : List Cmd → Option Cursor
  | [] => some s
  | i :: rest => (step s i).bind fun next => run next rest

theorem stepped (pass : step s i = some u) :
    s.frame.advance [i.instr] = some u.frame ∧ OK u ∧
    ∃ book, record s i = some book ∧ u.links = Join.retain book.links u.frame.table ∧
      u.allocators = book.allocators.filter u.frame.table.live := by
  obtain ⟨book,recStep,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨next,advance,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have valid := (Bundle.valid_iff book.links next.table).mp (by simpa [guard] using gate)
  exact ⟨advance,⟨fun _ _ edge => (List.mem_filter.mp edge).2,
    fun _ _ edge => valid (List.mem_filter.mp edge).1,fun _ mem => (List.mem_filter.mp mem).2⟩,
    book,recStep,rfl,rfl⟩

-- 旧边只受子实例退出影响。释放父槽不会把仍有义务的子槽从表上抹去。
theorem carried (pass : step s i = some u) (edge : (c,p) ∈ s.links)
    (live : u.frame.table.live c = true) : (c,p) ∈ u.links := by
  obtain ⟨_,_,book,added,eq,_⟩ := stepped pass
  rw [eq]
  apply List.mem_filter.mpr
  refine ⟨?_,live⟩
  cases i with
  | free => cases added; exact edge
  | event e =>
    cases e with
    | alloc =>
      obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp added
      split at more
      · cases more; exact List.mem_cons_of_mem _ edge
      · contradiction
    | root | read | write | move => cases added; exact edge

theorem fresh {x : Name} {n : Nat} {g : State}
    (pass : f.advance [.create x c n] = some g) :
    f.table.live c = false ∧ g.table.live c = true := by
  have ran := Frame.advance_iff.mp pass
  cases name : f.env x <;> cases live : f.table.live c <;>
    simp [evalWith,lower,resolve,execute,Table.step,name,live] at ran
  rw [← ran.2]
  simp [put]

theorem allocated {x provider : Name} {n : Nat} {kind : Kind} (ok : OK s)
    (pass : step s (.event (.alloc x c n kind provider)) = some u) :
    s.frame.table.live c = false ∧ u.frame.table.live c = true ∧
    ∃ parent, s.frame.env provider = some parent ∧ parent ∈ s.allocators ∧
      (∀ p, (c,p) ∈ u.links ↔ p = parent) := by
  obtain ⟨advance,_,book,added,eq,_⟩ := stepped pass
  obtain ⟨dead,live⟩ := fresh advance
  obtain ⟨parent,found,more⟩ := Option.bind_eq_some_iff.mp added
  split at more
  case isFalse => contradiction
  rename_i alloc
  cases more
  refine ⟨dead,live,parent,found,alloc,fun p => ?_⟩
  have absent : (c,p) ∉ s.links := fun e => by simpa [dead] using ok.current e
  rw [eq]
  simp [Join.retain,History.add,Cursor.book,live,absent]

theorem root {x : Name} {n : Nat} {kind : Kind} (ok : OK s)
    (pass : step s (.event (.root x c n kind)) = some u) : ∀ p, (c,p) ∉ u.links := by
  obtain ⟨advance,_,book,added,eq,_⟩ := stepped pass
  have dead := (fresh advance).1
  cases added
  intro p edge
  rw [eq] at edge
  have live := ok.current (c := c) (p := p) (List.mem_filter.mp edge).1
  simp [dead] at live

theorem run_append : run s (xs ++ ys) = (run s xs).bind (fun u => run u ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.cons_append,run]
    cases step s i <;> simp [ih]

theorem advanced (initial : OK s) (pass : run s xs = some u) :
    s.frame.advance (xs.map Cmd.instr) = some u.frame ∧ OK u := by
  induction xs generalizing s with
  | nil => cases pass; exact ⟨Frame.advance_iff.mpr rfl,initial⟩
  | cons i xs ih =>
    obtain ⟨m,one,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨first,ok,_⟩ := stepped one
    obtain ⟨last,good⟩ := ih ok rest
    exact ⟨Target.cat first last,good⟩

theorem sound (initial : OK s) (pass : run s xs = some u) (wf : NoFuture h)
    (entry : project h = s.frame.table) :
    ∃ k, evalWith Heap.step s.frame.env h (xs.map Cmd.instr) = some (u.frame.env,k) ∧
      project k = u.frame.table ∧ NoFuture k ∧ Valid u.links (project k) := by
  obtain ⟨advance,good⟩ := advanced initial pass
  have typed := Frame.advance_iff.mp advance
  rw [← entry] at typed
  obtain ⟨_,k,ran,proj,safe⟩ := Owner.sound wf (entry.symm ▸ s.frame.owns) typed
  exact ⟨k,ran,proj,safe,proj.symm ▸ good.valid⟩

-- 空槽不会被任何名字、依赖或分配器资格引用。这里的 Frame [] 不携带活动借用。
theorem vacant (ok : OK s) (dead : s.frame.table.live c = false) :
    (∀ y, s.frame.env y ≠ some c) ∧ (∀ a, s.frame.table.refs a ≠ some c) ∧
    c ∉ s.allocators ∧ ∀ p, (c,p) ∉ s.links ∧ (p,c) ∉ s.links := by
  refine ⟨(s.frame.owns.vacant_iff c).mp dead,fun a => ?_,fun mem => ?_,fun p => ⟨?_,?_⟩⟩
  · simp [s.frame.covers a (by simp)]
  · simpa [dead] using ok.providers c mem
  · intro e; simpa [dead] using ok.current e
  · intro e; simpa [dead] using ok.valid e (ok.current e)

theorem released {x : Name} (bound : s.frame.env x = some c)
    (pass : step s (.free x) = some u) :
    u.frame.table.live c = false ∧ c ∉ u.allocators ∧
    ∀ p, (c,p) ∉ u.links ∧ (p,c) ∉ u.links := by
  obtain ⟨first,ok,_⟩ := stepped pass
  have ran := Frame.advance_iff.mp first
  cases live : s.frame.table.live c <;>
    simp [Cmd.instr,evalWith,lower,resolve,execute,Table.step,Table.lookup,bound,live] at ran
  have dead : u.frame.table.live c = false := by rw [← ran.2]; simp [Table.applyAt,put]
  exact ⟨dead,(vacant ok dead).2.2⟩

private theorem one_epoch {env out : Env} {op : Instr}
    (ran : evalWith Heap.step env h [op] = some (out,k))
    (live : (k.data p).isSome = true) : k.epoch p = h.epoch p := by
  obtain ⟨⟨_,ops⟩,lo,more⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,exec,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨⟨_,us⟩,res,rest⟩ := Option.bind_eq_some_iff.mp lo
  simp [lower] at rest
  rw [← rest.2] at exec
  have short : us = [] ∨ ∃ a, us = [a] := by
    cases op <;> simp [resolve,Option.bind_eq_some_iff] at res <;> grind
  rcases short with rfl | ⟨a,rfl⟩
  · cases exec; rfl
  obtain ⟨_,one,finish⟩ := Option.bind_eq_some_iff.mp exec
  cases finish
  cases a with
  | create => rw [Heap.step] at one; split at one <;> cases one; rfl
  | use place action =>
    obtain ⟨slot,_,more⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    cases action <;> try rfl
    by_cases hit : p = slot <;> simp [Heap.applyAt,put,hit] at live ⊢

-- 从活槽出发，逐步检查它是否一直存活。该条件不读取参考堆。
def Stays (s : Cursor) (c : Slot) : List Cmd → Prop
  | [] => True
  | i :: rest => ∃ m, step s i = some m ∧ m.frame.table.live c = true ∧ Stays m c rest

-- 子实例没有中断时，依赖边一直存在，父槽也不可能中途消失。
theorem Stays.carries (keep : Stays s c xs) (pass : run s xs = some u)
    (edge : (c,p) ∈ s.links) : (c,p) ∈ u.links ∧ Stays s p xs := by
  induction xs generalizing s with
  | nil => cases pass; exact ⟨edge, trivial⟩
  | cons i xs ih =>
    obtain ⟨m,one,live,rest⟩ := keep
    have next := carried one edge live
    have later : run m xs = some u := by simpa [run,one] using pass
    obtain ⟨last,parent⟩ := ih rest later next
    exact ⟨last,m,one,(stepped one).2.1.valid next live,parent⟩

-- 每条所有者指令执行后，指定槽都存活。入口存活由调用方的依赖边给出。
-- 这里仅使用检查表。即使分支汇合后已丢弃创建来源，也可按实际指令组合。
def LiveThrough (env : Env) (t : Table) (c : Slot) : List Instr → Prop
  | [] => True
  | i :: rest => ∃ next, evalWith Table.step env t [i] = some next ∧
      next.2.live c = true ∧ LiveThrough next.1 next.2 c rest

theorem LiveThrough.append_iff {env mid : Env} {t u : Table} {a b : List Instr}
    (first : evalWith Table.step env t a = some (mid,u)) :
    LiveThrough env t c (a ++ b) ↔ LiveThrough env t c a ∧ LiveThrough mid u c b := by
  induction a generalizing env t with
  | nil => cases first; simp [LiveThrough]
  | cons i a ih =>
    rw [← List.singleton_append,eval_append] at first
    obtain ⟨⟨e,v⟩,one,rest⟩ := Option.bind_eq_some_iff.mp first
    simp [LiveThrough,one,ih rest,and_assoc]

theorem stays_iff_liveThrough (pass : run s xs = some u) :
    Stays s c xs ↔ LiveThrough s.frame.env s.frame.table c (xs.map Cmd.instr) := by
  induction xs generalizing s with
  | nil => simp [Stays,LiveThrough]
  | cons i xs ih =>
    obtain ⟨m,one,rest⟩ := Option.bind_eq_some_iff.mp pass
    have typed := Frame.advance_iff.mp (stepped one).1
    simp [Stays,LiveThrough,one,typed,ih rest]

-- 用带世代的参考堆复核逐步存活判定，包含同名同槽重建。
theorem liveThrough_iff_epoch {env out : Env} {t tab : Table} {code : List Instr}
    (pass : evalWith Table.step env t code = some (out,tab))
    (wf : NoFuture h) (entry : project h = t) (owns : OwnOK env t) (alive : t.live c = true)
    (ran : evalWith Heap.step env h code = some (out,k)) :
    LiveThrough env t c code ↔ k.epoch c = h.epoch c := by
  induction code generalizing env t h with
  | nil => cases pass; cases ran; exact iff_of_true trivial rfl
  | cons i code ih =>
    rw [← List.singleton_append,eval_append] at pass ran
    obtain ⟨⟨e,v⟩,one,rest⟩ := Option.bind_eq_some_iff.mp pass
    have typed := one
    rw [← entry] at typed
    obtain ⟨valid,before,exec,proj,safe⟩ := Owner.sound wf (entry.symm ▸ owns) typed
    rw [exec] at ran
    have later : evalWith Heap.step e before code = some (out,k) := ran
    simp [LiveThrough,one]
    have tail := fun live => ih rest safe proj valid live later
    constructor
    · rintro ⟨live,keep⟩
      have still : (before.data c).isSome = true := by
        change (project before).live c = true
        rw [proj]; exact live
      exact ((tail live).mp keep).trans (one_epoch exec still)
    · intro same
      have a := ReturnBalance.segment exec
      have b := ReturnBalance.segment later
      have mid : before.epoch c = h.epoch c :=
        Nat.le_antisymm (same ▸ b.epoch c) (a.epoch c)
      have was : (h.data c).isSome = true := by
        change (project h).live c = true
        rw [entry]; exact alive
      have live : v.live c = true := by
        rw [← proj]
        change (before.data c).isSome = true
        have birth := a.birth c
        cases eq : (before.data c).isSome <;> simp [ReturnBalance.births,was,eq,mid] at birth ⊢ <;> omega
      exact ⟨live,(tail live).mpr (same.trans mid.symm)⟩

theorem stays_iff_epoch (initial : OK s) (pass : run s xs = some u) (wf : NoFuture h)
    (entry : project h = s.frame.table) (alive : s.frame.table.live c = true)
    (ran : evalWith Heap.step s.frame.env h (xs.map Cmd.instr) = some (u.frame.env,k)) :
    Stays s c xs ↔ k.epoch c = h.epoch c := by
  rw [stays_iff_liveThrough pass]
  exact liveThrough_iff_epoch (Frame.advance_iff.mp (advanced initial pass).1)
    wf entry s.frame.owns alive ran

theorem continuous (initial : OK s) (pass : run s xs = some u) (wf : NoFuture h)
    (entry : project h = s.frame.table) (edge : (c,p) ∈ s.links)
    (ran : evalWith Heap.step s.frame.env h (xs.map Cmd.instr) = some (u.frame.env,k))
    (same : k.epoch c = h.epoch c) : (c,p) ∈ u.links ∧ k.epoch p = h.epoch p := by
  have live := initial.current edge
  have keep := (stays_iff_epoch initial pass wf entry live ran).mpr same
  obtain ⟨last,parent⟩ := keep.carries pass edge
  exact ⟨last,(stays_iff_epoch initial pass wf entry (initial.valid edge live) ran).mp parent⟩

theorem prefix_sound (initial : OK s) (pass : run s xs = some u) (wf : NoFuture h)
    (entry : project h = s.frame.table) (pre : ys <+: xs) :
    ∃ m k, run s ys = some m ∧
      evalWith Heap.step s.frame.env h (ys.map Cmd.instr) = some (m.frame.env,k) ∧
      project k = m.frame.table ∧ NoFuture k ∧ Valid m.links (project k) ∧
      ∀ ⦃a b⦄, (a,b) ∈ s.links → k.epoch a = h.epoch a →
        (a,b) ∈ m.links ∧ k.epoch b = h.epoch b := by
  obtain ⟨tail,rfl⟩ := pre
  rw [run_append] at pass
  obtain ⟨m,first,_⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨k,ran,proj,safe,valid⟩ := sound initial first wf entry
  exact ⟨m,k,first,ran,proj,safe,valid,fun _ _ edge => continuous initial first wf entry edge ran⟩

-- 旧接口接收擦除后的后段。这里要求每个创建都保留来源，直到依赖检查结束。
structure Input where
  setup : List Event
  excl : List Name
  yes : Arm
  no : Arm
  ret : Name
  tail : List Cmd

def Input.head (a : Input) : BranchCall := ⟨a.setup,a.excl,a.yes,a.no,a.ret,[]⟩

def Input.program (a : Input) : Program :=
  {a.head with tail := a.tail.map Cmd.instr}.scopedProgram

structure PlanAtJoin where
  body : Join.Body
  start : Cursor

def collect (a : Input) (plan : Plan) : Option (PlanAtJoin × Cursor) := do
  let (left,right) ← a.head.origins
  let .seq init (.seq (.branch yes no) (.block _)) ← some plan | none
  let body : Join.Body := ⟨init,yes,no,a.tail.map Cmd.instr⟩
  let mid ← Join.prepare left.links right.links body
  let start := merge mid left right
  let out ← run start a.tail
  return (⟨body,start⟩,out)

def check (a : Input) : Option PlanAtJoin := do
  let plan ← E.Program.check a.program
  return (← collect a plan).1

variable {a : Input} {q : PlanAtJoin} {b : Join.Body}

-- 这一步将从已检查程序中取出的指令块和带来源的后段对齐。
private theorem same_tail {init yes no : Plan} {tail : List Instr}
    (base : E.build Frame.start a.program = some (f,.seq init (.seq (.branch yes no) (.block tail)))) :
    tail = a.tail.map Cmd.instr := by
  unfold Input.program BranchCall.scopedProgram at base
  rw [E.build] at base
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp base
  obtain ⟨⟨_,_⟩,two,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  rw [E.build] at two
  obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp two
  obtain ⟨⟨_,_⟩,last,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  rw [E.build] at last
  obtain ⟨_,_,endEq⟩ := Option.bind_eq_some_iff.mp last
  cases endEq
  rfl

theorem collected {plan : Plan} (base : E.build Frame.start a.program = some (f,plan))
    (ok : collect a plan = some (q,u)) :
    plan = q.body.plan ∧ q.body.tail = a.tail.map Cmd.instr ∧
    (∃ l r, a.head.origins = some (l,r) ∧ a.head.SeparateSources l.links r.links ∧
      Join.prepare l.links r.links q.body = some q.start.frame ∧
      q.start = merge q.start.frame l r) ∧
    OK q.start ∧ run q.start a.tail = some u := by
  obtain ⟨⟨left,right⟩,src,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,hit,more⟩ := Option.bind_eq_some_iff.mp more
  cases hit
  split at more
  case h_2 => contradiction
  obtain ⟨mid,pre,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨last,done,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have aligned := same_tail base
  subst_vars
  have sources := BranchCall.inferred_each (b := a.head) (left := left.links)
    (right := right.links) (by simp [BranchCall.inferEach,src])
  refine ⟨rfl,rfl,⟨left,right,src,sources,pre,rfl⟩,merge_ok ?_,done⟩
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pre
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact (Bundle.valid_iff _ _).mp (by simpa [guard] using gate)

theorem verified (ok : check a = some q) :
    E.Program.check a.program = some q.body.plan ∧ q.body.tail = a.tail.map Cmd.instr ∧
    (∃ l r, a.head.origins = some (l,r) ∧ a.head.SeparateSources l.links r.links ∧
      Join.prepare l.links r.links q.body = some q.start.frame ∧
      q.start = merge q.start.frame l r) ∧
    OK q.start ∧ ∃ out, run q.start a.tail = some out := by
  obtain ⟨plan,base,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,out⟩,pass,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨rfl,t,src,good,done⟩ := collected (E.Program.check_iff.mp base) pass
  exact ⟨base,t,src,good,out,done⟩

def headOnly (b : Join.Body) : Join.Body := {b with tail := []}

theorem before_join (ok : check a = some q) :
    ∃ l r, a.head.SeparateSources l r ∧
      Join.inspect l r (headOnly q.body) = some q.start.links := by
  obtain ⟨_,_,⟨left,right,_,src,pre,eq⟩,_⟩ := verified ok
  refine ⟨left.links,right.links,src,?_⟩
  have same : Join.prepare left.links right.links (headOnly q.body) = some q.start.frame := pre
  have links := congrArg Cursor.links eq
  unfold Join.inspect
  simp only [same,links]
  rfl

-- 从任意实际到达汇合点的两段观察，恢复后段检查器使用的入口表。
theorem prepared {front branch : List Instr} {left right : Links}
    (pre : Join.prepare left right q.body = some q.start.frame)
    (init : Observe q.body.init front true)
    (arm : Observe (.branch q.body.yes q.body.no) branch true) :
    ∃ h, Owner.run (front ++ branch) = some (q.start.frame.env,h) ∧
      project h = q.start.frame.table ∧ NoFuture h := by
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pre
  obtain ⟨start,first,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨mid,arms,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
  have joined : mid.out = q.start.frame := Option.some.inj eq
  obtain ⟨_,frontPass,frontEq⟩ := walk_sound (d := left ++ right)
    (f := Frame.start) (g := start.out) ⟨start,first,rfl⟩ init
  have firstStep : Frame.start.advance front = some start.out :=
    (frontEq rfl) ▸ (scanned frontPass).1
  obtain ⟨yes,no⟩ := pass_choice (f := start.out) (g := mid.out)
    (a := walk left q.body.yes) (b := walk right q.body.no) ⟨mid,arms,rfl⟩
  have secondStep : start.out.advance branch = some mid.out := by
    cases arm with
    | left obs =>
      obtain ⟨_,pass,last⟩ := walk_sound yes obs
      exact last rfl ▸ (scanned pass).1
    | right obs =>
      obtain ⟨_,pass,last⟩ := walk_sound no obs
      exact last rfl ▸ (scanned pass).1
  rw [joined] at secondStep
  have wf : NoFuture {} := by intro x y z hit; cases hit
  exact (Owner.sound wf empty_ok (Frame.advance_iff.mp (Target.cat firstStep secondStep))).2

theorem reached {front branch : List Instr} (ok : check a = some q)
    (init : Observe q.body.init front true)
    (arm : Observe (.branch q.body.yes q.body.no) branch true) :
    ∃ h, Owner.run (front ++ branch) = some (q.start.frame.env,h) ∧
      project h = q.start.frame.table ∧ NoFuture h := by
  obtain ⟨_,_,⟨_,_,_,_,pre,_⟩,_⟩ := verified ok
  exact prepared pre init arm

-- 对共同后段的任意截断，原实例仍在时同时保护两臂的来源。
-- 复用同一槽位会改变子槽世代，新实例改由其自身的分配事件确定来源。
theorem after_join {front branch : List Instr} (ok : check a = some q)
    (init : Observe q.body.init front true)
    (arm : Observe (.branch q.body.yes q.body.no) branch true)
    (pre : ys <+: a.tail) :
    ∃ h m k, Owner.run (front ++ branch) = some (q.start.frame.env,h) ∧
      run q.start ys = some m ∧
      Owner.run ((front ++ branch) ++ ys.map Cmd.instr) = some (m.frame.env,k) ∧
      project k = m.frame.table ∧ NoFuture k ∧ Valid m.links (project k) ∧
      ∀ ⦃child parent⦄, (child,parent) ∈ q.start.links → k.epoch child = h.epoch child →
        (child,parent) ∈ m.links ∧ k.epoch parent = h.epoch parent := by
  obtain ⟨_,_,_,initial,out,done⟩ := verified ok
  obtain ⟨heap,first,entry,wf⟩ := reached ok init arm
  obtain ⟨m,last,path,ran,proj,safe,live,kept⟩ := prefix_sound initial done wf entry pre
  refine ⟨heap,m,last,first,path,?_,proj,safe,live,kept⟩
  unfold Owner.run at first ⊢
  rw [eval_append,first]
  exact ran

theorem new_source {x provider : Name} {n : Nat} {kind : Kind}
    (ok : check a = some q)
    (atSite : xs ++ [.event (.alloc x c n kind provider)] <+: a.tail) :
    ∃ before after parent, run q.start xs = some before ∧
      step before (.event (.alloc x c n kind provider)) = some after ∧
      before.frame.table.live c = false ∧ after.frame.table.live c = true ∧
      before.frame.env provider = some parent ∧ parent ∈ before.allocators ∧
      ∀ p, (c,p) ∈ after.links ↔ p = parent := by
  obtain ⟨_,_,_,initial,last,done⟩ := verified ok
  obtain ⟨tail,eq⟩ := atSite
  rw [← eq,List.append_assoc,run_append] at done
  obtain ⟨before,first,more⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨after,pass,_⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨vacant,live,parent,bound,alloc,edges⟩ := allocated (advanced initial first).2 pass
  exact ⟨before,after,parent,first,pass,vacant,live,bound,alloc,edges⟩

theorem closed {ops : List Instr} (ok : check a = some q) (seen : Observe q.body.plan ops true) :
    Owner.ClosedRun ops :=
  E.Program.closed (verified ok).1 seen

end SHITalgebra.E.Dep.Renew
