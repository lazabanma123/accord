import SHITalgebra.Core.E.DepBirth

/-! 汇合后按当前依赖生成共同的清理顺序。边 (c,p) 表示 c 先于 p 释放。
这里只处理整槽内存，没有可观察的自定义析构。 -/
namespace SHITalgebra.E.Dep.Flow.Partial
open Owner
open Bundle (Links)
open Renew (Cmd Cursor)

variable {d : Links} {pool order : List Slot} {x : Slot} {n : Nat}

/-- 每条内部边都向后，且没有自环。 -/
def Legal (d : Links) (order : List Slot) : Prop :=
  order.Pairwise (fun p c => (c,p) ∉ d) ∧ ∀ x ∈ order, (x,x) ∉ d

def ready (d : Links) (pool : List Slot) (p : Slot) :=
  pool.all fun c => !d.contains (c,p)

theorem ready_iff : ready d pool x = true ↔ ∀ c ∈ pool, (c,x) ∉ d := by
  simp [ready]

private theorem head_ready (ok : Legal d (x :: order)) (perm : pool.Perm (x :: order)) :
    ready d pool x = true := by
  apply ready_iff.mpr
  intro c mem
  rcases List.mem_cons.mp (perm.subset mem) with rfl | rest
  · exact ok.2 _ (by simp)
  · exact (List.pairwise_cons.mp ok.1).1 c rest

theorem Legal.sub {small : List Slot} (ok : Legal d order) (sub : small.Sublist order) :
    Legal d small :=
  ⟨ok.1.sublist sub,fun c mem => ok.2 c (sub.subset mem)⟩

-- 每步取一个没有待释放子槽的槽。预算只由待清理的槽数决定。
private def walk (d : Links) : Nat → List Slot → Option (List Slot)
  | _, [] => some []
  | 0, _ :: _ => none
  | n+1, p :: ps => do
    let todo := p :: ps
    let x ← todo.find? (ready d todo)
    let tail ← walk d n (todo.erase x)
    return x :: tail

def schedule (d : Links) (pool : List Slot) := walk d pool.length pool

private theorem walked (pass : walk d n pool = some order) :
    pool.Perm order ∧ Legal d order := by
  induction n generalizing pool order with
  | zero =>
    cases pool <;> simp [walk] at pass
    subst order; simp [Legal]
  | succ n ih =>
    cases pool with
    | nil => cases pass; simp [Legal]
    | cons p ps =>
      rw [walk] at pass
      obtain ⟨z,found,rest⟩ := Option.bind_eq_some_iff.mp pass
      obtain ⟨tail,run,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨perm,ok⟩ := ih run
      have same := (List.perm_cons_erase (List.mem_of_find?_eq_some found)).trans (perm.cons z)
      have safe := ready_iff.mp (List.find?_some found)
      refine ⟨same,List.pairwise_cons.mpr ⟨fun c h => safe c
        (same.symm.subset (List.mem_cons_of_mem _ h)),ok.1⟩,?_⟩
      intro c mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact safe _ (List.mem_of_find?_eq_some found)
      · exact ok.2 c h

theorem scheduled (pass : schedule d pool = some order) : pool.Perm order ∧ Legal d order :=
  walked pass

-- 只要存在一个可行顺序，它的首项就可取。算法选了别的可取项也不会堵死后续。
private theorem complete (size : pool.length = n) (perm : pool.Perm order) (ok : Legal d order) :
    (walk d n pool).isSome = true := by
  induction n generalizing pool order with
  | zero => simp at size; subst pool; rfl
  | succ n ih =>
    cases pool with
    | nil => contradiction
    | cons p ps =>
      rw [walk]
      cases found : (p :: ps).find? (ready d (p :: ps)) with
      | none =>
        cases order with
        | nil => cases perm.eq_nil
        | cons x xs =>
          exact ((List.find?_eq_none.mp found) x (perm.symm.subset (by simp))
            (head_ready ok perm)).elim
      | some z =>
        have shorter : ((p :: ps).erase z).length = n := by
          rw [List.length_erase_of_mem (List.mem_of_find?_eq_some found),size]; rfl
        obtain ⟨out,done⟩ := Option.isSome_iff_exists.mp
          (ih shorter (perm.erase z) (ok.sub List.erase_sublist))
        simp [done]

theorem schedule_iff : (schedule d pool).isSome = true ↔
    ∃ order, pool.Perm order ∧ Legal d order := by
  constructor
  · intro pass
    obtain ⟨o,eq⟩ := Option.isSome_iff_exists.mp pass
    exact ⟨o,scheduled eq⟩
  · rintro ⟨o,perm,ok⟩
    exact complete rfl perm ok

variable {l r : Cursor}

theorem legal_join : Legal (join l r).links order ↔ Legal l.links order ∧ Legal r.links order := by
  induction order with
  | nil => simp [Legal]
  | cons x xs ih =>
    have cons (e : Links) : Legal e (x :: xs) ↔
        (∀ c ∈ xs, (c,x) ∉ e) ∧ (x,x) ∉ e ∧ Legal e xs := by
      simp [Legal,List.pairwise_cons]; grind
    simp only [cons,ih,links_iff,not_or]
    grind

theorem common_iff : (schedule (join l r).links pool).isSome = true ↔
    ∃ order, pool.Perm order ∧ Legal l.links order ∧ Legal r.links order := by
  simp only [schedule_iff,legal_join]

-- 只收集当前绑定的槽。候选名可重复或已移走，不从变量名推断资源年龄。
def collect (env : Env) : List Name → List Slot
  | [] => []
  | x :: rest =>
    let pool := collect env rest
    match env x with
    | none => pool
    | some z => if z ∈ pool then pool else z :: pool

variable {env : Env} {locals : List Name} {s u : Cursor} {c whole : Code} {i : Birth.Point}

theorem collected : (collect env locals).Nodup ∧
    ∀ z, z ∈ collect env locals ↔ ∃ y ∈ locals, env y = some z := by
  induction locals with
  | nil => simp [collect]
  | cons y ys ih =>
    rw [collect]
    cases e : env y with
    | none => simpa [e] using ih
    | some v =>
      dsimp only
      split
      · rename_i old
        refine ⟨ih.1,fun z => ?_⟩
        simp only [ih.2]
        have := (ih.2 v).mp old
        grind
      · rename_i new
        refine ⟨List.nodup_cons.mpr ⟨new,ih.1⟩,fun z => ?_⟩
        simp [ih.2,e,eq_comm]

-- Birth.close 按传入序列的逆序释放。这里只把合法顺序反转后作为参数，
-- 不声称它是任一条路径的创建历史。
def arrange (out : Cursor) (ns : List Name) : Option Birth.Point := do
  let order ← schedule out.links (collect out.frame.env ns).reverse
  return ⟨out,order.reverse⟩

def prepare (c : Code) : Option Birth.Point := do
  let out ← build emptyState c
  arrange out (E.names c.program)

theorem catalog (base : build emptyState c = some u) :
    Birth.Current u.frame.table (collect u.frame.env (E.names c.program)).reverse := by
  have outside := (E.verified (Flow.verified empty_ok base).2).1
  have all := collected (env := u.frame.env) (locals := E.names c.program)
  refine ⟨all.1.perm (List.reverse_perm _).symm,fun z => ?_⟩
  rw [List.mem_reverse,all.2,u.frame.owns.cover]
  constructor
  · rintro ⟨y,_,bound⟩; exact ⟨y,bound⟩
  · rintro ⟨y,bound⟩
    refine ⟨y,?_,bound⟩
    apply Classical.byContradiction
    intro absent
    rw [outside y absent] at bound
    contradiction

theorem prepare_iff (base : build emptyState c = some u) :
    (prepare c).isSome = true ↔ ∃ order, Birth.Current u.frame.table order ∧ Legal u.links order := by
  have all := catalog base
  unfold prepare
  rw [base]
  change ((schedule u.links (collect u.frame.env (E.names c.program)).reverse).bind
    (fun ord => some (Birth.Point.mk u ord.reverse))).isSome = true ↔ _
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,pass⟩
    obtain ⟨ord,sorted,_⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨perm,ok⟩ := scheduled sorted
    exact ⟨ord,⟨all.1.perm perm,fun x => perm.mem_iff.symm.trans (all.2 x)⟩,ok⟩
  · rintro ⟨ord,live,ok⟩
    have perm := (List.perm_ext_iff_of_nodup all.1 live.1).mpr
      (fun z => (all.2 z).trans (live.2 z).symm)
    obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp (schedule_iff.mpr ⟨ord,perm,ok⟩)
    rw [h]
    exact ⟨_,rfl⟩

theorem prepared (pass : prepare c = some i) :
    build emptyState c = some i.state ∧ Birth.Current i.state.frame.table i.age ∧
    Legal i.state.links i.age.reverse := by
  obtain ⟨out,checked,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨ord,sorted,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨rev,ok⟩ := scheduled sorted
  have perm := rev.trans (List.reverse_perm _).symm
  have all := catalog checked
  exact ⟨checked,⟨all.1.perm perm,fun x => perm.mem_iff.symm.trans (all.2 x)⟩,by simpa using ok⟩

-- 循环回边保持资源帧和依赖集合，因此同一顺序适用于下一轮。
theorem reentry (eq : Balanced s u) (live : Birth.Current s.frame.table order)
    (ok : Legal s.links order) :
    Birth.Current u.frame.table order ∧ Legal u.links order := by
  rw [← eq.1]
  exact ⟨live,ok.1.imp (fun h e => h ((eq.2.1 _).mpr e)),
    fun z mem e => ok.2 z mem ((eq.2.1 _).mpr e)⟩

def finish (c : Code) : Option Code := do
  let point ← prepare c
  let clean ← Birth.close point (E.names c.program)
  let whole := Code.seq c (.block clean)
  let _ ← Flow.check whole
  return whole

theorem finished (pass : finish c = some whole) :
    Flow.check whole = some whole.plan ∧
    ∃ point clean, prepare c = some point ∧ Birth.close point (E.names c.program) = some clean ∧
      whole = .seq c (.block clean) := by
  obtain ⟨point,first,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨clean,done,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨q,ok,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have align : q = (Code.seq c (.block clean)).plan := by
    unfold Flow.check at ok
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp ok
    split at e
    · exact (Option.some.inj e).symm
    · contradiction
  exact ⟨align ▸ ok,point,clean,first,done,rfl⟩

theorem emitted (pass : finish c = some whole) :
    ∃ out clean last slots, build emptyState c = some out ∧ whole = .seq c (.block clean) ∧
      lower out.frame.env (clean.map Cmd.instr) = some (last,Bundle.frees slots) ∧
      Birth.Current out.frame.table slots ∧ Legal out.links slots := by
  obtain ⟨good,point,clean,prep,done,rfl⟩ := finished pass
  obtain ⟨base,live,ok⟩ := prepared prep
  obtain ⟨last,slots,sub,lo,_⟩ := (Birth.ordered done).2
  refine ⟨_,clean,last,slots,base,rfl,lo,⟨(live.1.perm (List.reverse_perm _).symm).sublist sub,?_⟩,
    ok.sub sub⟩
  obtain ⟨_,exit,run,empty,_⟩ := Flow.checked good
  obtain ⟨mid,front,lastStep⟩ := seq_iff.mp run
  cases Option.some.inj (base.symm.trans front)
  have ran := Frame.advance_iff.mp
    (Renew.advanced (xs := clean) (Flow.verified empty_ok base).1 lastStep).1
  rw [empty] at ran
  unfold evalWith at ran
  rw [lo] at ran
  obtain ⟨_,sameOps,more⟩ := Option.bind_eq_some_iff.mp ran
  cases sameOps
  obtain ⟨v,table,eq⟩ := Option.bind_eq_some_iff.mp more
  have target : v = Frame.start.table := congrArg Prod.snd (Option.some.inj eq)
  subst v
  intro z
  constructor
  · exact fun mem => (live.2 z).mp (List.mem_reverse.mp (sub.subset mem))
  · intro alive
    apply Classical.byContradiction
    intro missing
    have bad := (Bundle.after_frees table z).mpr ⟨alive,missing⟩
    contradiction

-- 汇合后的实际释放序列同时满足两侧的约束。
theorem branch_cleanup {a b : Code} (pass : finish (.branch a b) = some whole) :
    ∃ left right clean last slots, build emptyState a = some left ∧
      build emptyState b = some right ∧ left.frame = right.frame ∧
      whole = .seq (.branch a b) (.block clean) ∧
      lower left.frame.env (clean.map Cmd.instr) = some (last,Bundle.frees slots) ∧
      Birth.Current left.frame.table slots ∧ Legal left.links slots ∧ Legal right.links slots := by
  obtain ⟨out,clean,last,slots,base,eq,lo,live,ok⟩ := emitted pass
  obtain ⟨a,b,one,two,align,rfl⟩ := (branch_iff empty_ok).mp base
  exact ⟨a,b,clean,last,slots,one,two,align,eq,lo,live,legal_join.mp ok⟩

-- 判断点的绑定、依赖和分配器资格由 Flow 检查。回边无需恢复独立槽的创建先后。
open Jumps (Loop)
variable {before after : Code} {p : Loop} {xs ys : List Instr}

def check (before : Code) (p : Loop) (after : Code) : Option Code := do
  let first := Code.seq before (.block p.test)
  let head ← prepare first
  let l ← Birth.edge p head true
  let r ← Birth.edge p head false
  let body := Jumps.rounds p (fun b => if b then l else r)
  finish (.seq first (.seq body after))

theorem assembled (pass : check before p after = some whole) :
    ∃ head ops, prepare (.seq before (.block p.test)) = some head ∧
      (∀ b, Birth.edge p head b = some (ops b)) ∧
      finish (.seq (.seq before (.block p.test)) (.seq (Jumps.rounds p ops) after)) =
        some whole := by
  obtain ⟨head,first,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨l,left,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨r,right,last⟩ := Option.bind_eq_some_iff.mp more
  exact ⟨head,(fun i => if i then l else r),first,by intro i; cases i <;> assumption,last⟩

theorem checked (pass : check before p after = some whole) :
    Flow.check whole = some whole.plan ∧ E.Program.check whole.program = some whole.plan := by
  obtain ⟨_,_,_,_,done⟩ := assembled pass
  have good := (finished done).1
  exact ⟨good,(Flow.checked good).1⟩

theorem execution (pass : check before p after = some whole)
    (front : Observe before.plan xs true) (tail : Observe after.plan ys true) (choices : List Bool) :
    ∃ head ops, ∃ clean : List Cmd,
      prepare (.seq before (.block p.test)) = some head ∧
      (∀ b, Birth.edge p head b = some (ops b)) ∧
      Observe whole.plan (((xs ++ p.erase.test) ++ (Birth.trace p ops choices ++ ys)) ++
        clean.map Cmd.instr) true := by
  obtain ⟨head,ops,prep,gen,done⟩ := assembled pass
  obtain ⟨_,_,clean,_,_,rfl⟩ := finished done
  exact ⟨head,ops,clean,prep,gen,.next (.next (.next front .done)
    (.next (Birth.path choices) tail)) .done⟩

theorem closed (pass : check before p after = some whole) (seen : Observe whole.plan xs true) :
    Owner.ClosedRun xs :=
  Flow.closed (checked pass).1 seen

-- 调用者只需接收返回点的 Cursor。作用域内曾经清理过的临时名字不会成为候选。
open Renew (Input PlanAtJoin)

def link (source : Input) (tail : Code) : Option (PlanAtJoin × List Cmd) := do
  let (_,plan) ← E.build Frame.start source.program
  let (_,mid) ← Renew.collect source plan
  let out ← build mid tail
  let ns := E.names (.seq source.program tail.program)
  let point ← arrange out ns
  let clean ← Birth.close point ns
  let q ← Flow.link source (.seq tail (.block clean))
  return (q,clean)

variable {source : Input} {tail : Code} {q : PlanAtJoin} {clean : List Cmd}

theorem linked (pass : link source tail = some (q,clean)) :
    Flow.link source (.seq tail (.block clean)) = some q ∧
    ∃ mid out last slots, Renew.run q.start source.tail = some mid ∧ build mid tail = some out ∧
      lower out.frame.env (clean.map Cmd.instr) = some (last,Bundle.frees slots) ∧
      slots.Nodup ∧ Legal out.links slots := by
  obtain ⟨⟨_,plan⟩,first,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨init,mid⟩,data,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨out,base,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨point,prep,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨ops,done,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,full,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨ord,sorted,assign⟩ := Option.bind_eq_some_iff.mp prep
  cases assign
  obtain ⟨perm,ok⟩ := scheduled sorted
  obtain ⟨last,slots,sub,lo,_⟩ := (Birth.ordered done).2
  change slots.Sublist ord.reverse.reverse at sub
  rw [List.reverse_reverse] at sub
  have unique := (collected.1.perm (List.reverse_perm _).symm).perm perm
  have actual := (Flow.linked full).1
  have entry := E.Program.check_iff.mp actual
  rw [E.build,first] at entry
  obtain ⟨_,e,rest⟩ := Option.bind_eq_some_iff.mp entry
  cases e
  obtain ⟨⟨_,_⟩,_,lastEq⟩ := Option.bind_eq_some_iff.mp rest
  have align := (Plan.seq.inj (congrArg Prod.snd (Option.some.inj lastEq))).1
  have copy := full
  unfold Flow.link at copy
  rw [actual,← align] at copy
  simp [data] at copy
  have ran := (Renew.collected first data).2.2.2.2
  refine ⟨full,mid,out,last,slots,?_,base,lo,unique.sublist sub,ok.sub sub⟩
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp copy
  cases result
  exact ran

theorem link_closed (pass : link source tail = some (q,clean))
    (seen : Observe (.seq q.body.plan (.seq tail.plan (.block (clean.map Cmd.instr)))) xs true) :
    Owner.ClosedRun xs :=
  Flow.link_closed (linked pass).1 seen

-- 显式在各自作用域内结清的片段不向汇合点传递历史依赖。
theorem empty_exit : Flow.check c = some c.plan ↔ build emptyState c = some emptyState := by
  constructor
  · intro pass
    obtain ⟨_,⟨frame,links,alloc⟩,run,eq,none,empty⟩ := Flow.checked pass
    change frame = Frame.start at eq
    change links = [] at none
    change alloc = [] at empty
    subst frame links alloc
    exact run
  · intro pass
    unfold Flow.check
    rw [pass]
    simp [emptyState,same]

theorem compose {a b : Code} (left : Flow.check a = some a.plan)
    (right : Flow.check b = some b.plan) :
    Flow.check (.seq a b) = some (Code.seq a b).plan ∧
    Flow.check (.branch a b) = some (Code.branch a b).plan := by
  have l := empty_exit.mp left
  have r := empty_exit.mp right
  exact ⟨empty_exit.mpr (seq_iff.mpr ⟨_,l,r⟩),
    empty_exit.mpr ((branch_iff empty_ok).mpr ⟨_,_,l,r,rfl,rfl⟩)⟩

theorem local_loop (pass : Flow.check c = some c.plan) :
    Flow.check (.loop c) = some (Code.loop c).plan :=
  empty_exit.mpr ((loop_iff empty_ok).mpr
    ⟨rfl,_,empty_exit.mp pass,rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩)

theorem local_branch {a b left right : Code}
    (l : finish a = some left) (r : finish b = some right) :
    Flow.check (.branch left right) = some (Code.branch left right).plan ∧
    E.Program.check (.branch left.program right.program) = some (.branch left.plan right.plan) := by
  have good := (compose (finished l).1 (finished r).1).2
  exact ⟨good,(Flow.checked good).1⟩

end SHITalgebra.E.Dep.Flow.Partial
