import SHITalgebra.Core.E.Check

/-! 顺序解释器的控制流和资源投影。只处理默认堆、无别名的整槽所有者。 -/
namespace Accord
open SHITalgebra

-- 每条边都保留目的地。只有正常完成的边可以进入顺序后段。
inductive Exit where
  | returned | stop | again
  deriving Inhabited, BEq, Repr

inductive Control (α : Type) where
  | block (ops : List α)
  | seq (a b : Control α)
  | branch (yes no : Control α)
  | loop (test : List α) (body : Control α)
  | exit (dest : Exit)
  deriving Inhabited

abbrev Projection := Control Owner.Instr

namespace Projection

-- 从空帧出发，整槽指令无法引入别名。Frame.owns 保证名字与活槽一一对应。
-- 只接受默认堆：0 固定，所有非根对象同为其独占的 i32 子对象。
private structure Frame where
  state : E.State := Owner.Frame.start
  live : List Nat := []

private def track (live : List Nat) : Owner.Instr → Option (List Nat)
  | .create x s _ => do
    guard (if x == 0 then s == 0 && live.isEmpty else s != 0 && live.contains 0)
    return x :: live
  | .move x y => do
    guard (x != 0 && y != 0)
    return y :: live.erase x
  | .free x => do
    guard (x != 0 || live == [0])
    return live.erase x
  | .read x | .write x _ => do
    guard (x != 0)
    return live

private def Frame.advance (f : Frame) (ops : List Owner.Instr) : Option (Frame × List Owner.Instr) := do
  let (next,.block approved) ← E.build f.state (.block ops) | none
  let live ← ops.foldlM track f.live
  return (⟨next, live⟩, approved)

-- 按目标的活绑定顺序对齐两张表，槽号之间的对应由同一列的两个槽确定。
-- 实际创建时按执行帧重新选空槽，绝不把代表路径的槽号写死在回边上。
private def aligned (target out : Frame) : Bool :=
  target.live.length == out.live.length &&
    target.live.all (fun x => (out.state.env x).isSome)

-- 继续出口可以共同移走外层绑定，却不能把局部名字带出分支。
-- 名字不减少时仍用入口作代表，保持原来的换槽和回边检查。
private def branchTarget (entry : Frame) (next : List Frame) : Frame :=
  let first := next.headD entry
  if first.live.length < entry.live.length && first.live.all (fun x => (entry.state.env x).isSome)
    then first else entry

-- 能直接表示为严格 E.Program 的部分保留整棵投影；跨槽重命名或分流跳转
-- 由各段的 E.build 和目标比较组合检查，不把跳过的语句接回跳转路径。
private structure Checked where
  fall : Option Frame
  strict : Option E.Program
  plan : Projection
  -- 记录所有继续出口和跳转目标是否精确对齐，不要求实际展开后段。
  routed : Bool

private def verify (entry : Frame) (loopHead : Option Frame) : Projection → Option Checked
  | .block ops => do
    let (out, approved) ← entry.advance ops
    return ⟨some out, some (.block ops), .block approved, true⟩
  | .exit .returned => do
    guard entry.live.isEmpty
    return ⟨none, some (.block []), .exit .returned, true⟩
  | .exit dest => do
    let target ← loopHead
    guard (aligned target entry)
    return ⟨none, none, .exit dest, E.same target.state entry.state entry.live⟩
  | .seq a b => do
    let left ← verify entry loopHead a
    let mid ← left.fall
    let right ← verify mid loopHead b
    return ⟨right.fall, E.Program.seq <$> left.strict <*> right.strict, .seq left.plan right.plan,
      left.routed && right.routed⟩
  | .branch a b => do
    let l ← verify entry loopHead a
    let r ← verify entry loopHead b
    let next := l.fall.toList ++ r.fall.toList
    let target := branchTarget entry next
    guard (next.all (aligned target))
    let sameSlots := next.all (fun f => E.same target.state f.state f.live)
    let exactJoin := l.fall.isSome == r.fall.isSome && sameSlots
    let strict := if exactJoin then E.Program.branch <$> l.strict <*> r.strict else none
    return ⟨if next.isEmpty then none else some target, strict, .branch l.plan r.plan,
      l.routed && r.routed && sameSlots⟩
  | .loop test body => do
    guard (test.all (fun i => i matches .read _ | .write ..))
    let (head, approved) ← entry.advance test
    let inner ← verify head (some head) body
    guard (inner.fall.all (aligned head))
    let sameSlots := inner.fall.all (fun f => E.same head.state f.state f.live)
    let strict := do
      let _ ← inner.fall
      guard sameSlots
      let p ← inner.strict
      pure (E.Program.seq (.block test) (.loop (.seq p (.block test))))
    return ⟨some head, strict, .loop approved inner.plan, inner.routed && sameSlots⟩

private def inspect? (p : Projection) : Option Checked := do
  let result ← verify {} none p
  guard result.fall.isNone
  if let some core := result.strict then
    guard (E.check [] (.part (.core core))).isSome
  return result

def plan? (p : Projection) : Option Projection := (inspect? p).map (·.plan)

/-- 取出已由 E.check 直接检查的整树，供验证与覆盖统计使用。 -/
def strict? (p : Projection) : Option E.Program := (inspect? p).bind (·.strict)

/-- 通过检查且所有到达同一目标的出口精确对齐。换槽仍由原分段检查处理。 -/
def routesExits (p : Projection) : Bool := (inspect? p).any (·.routed)

private def loopFree : Projection → Bool
  | .seq a b | .branch a b => loopFree a && loopFree b
  | .loop .. => false
  | _ => true

/-- 无循环的提前返回定理保留原有适用范围。 -/
def routesReturns (p : Projection) : Bool := routesExits p && loopFree p

def check (p : Projection) : Bool := (plan? p).isSome

-- 汇合时不仅要排除遗漏的名字，还要排除重复项掩盖的额外绑定。
private structure Covers (env : Owner.Env) (live : List Nat) : Prop where
  unique : live.Nodup
  names : ∀ x, x ∈ live ↔ (env x).isSome = true

private theorem Covers.absent {env live} (h : Covers env live) (x : Nat)
    (miss : x ∉ live) : env x = none := by
  by_cases eq : env x = none
  · exact eq
  · exact False.elim (miss ((h.names x).mpr (Option.isSome_iff_ne_none.mpr eq)))

private theorem initial : Covers Owner.Frame.start.env [] :=
  ⟨.nil, fun x => by simp [Owner.Frame.start, Owner.empty]⟩

private theorem track_covers {e g : Owner.Env} {xs ys : List Nat} {i : Owner.Instr}
    {ops : List SHITalgebra.Op} (cov : Covers e xs) (ran : Owner.resolve e i = some (g,ops))
    (tracked : track xs i = some ys) : Covers g ys := by
  cases i with
  | create x slot value =>
    simp [Owner.resolve] at ran
    obtain ⟨hx,rfl,rfl⟩ := ran
    rw [track] at tracked
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tracked
    cases eq
    refine ⟨List.nodup_cons.mpr ⟨by simp [cov.names,hx], cov.unique⟩,fun z => ?_⟩
    by_cases eq : z = x <;> simp [put,eq,cov.names,hx]
  | move x y =>
    cases hx : e x <;> cases hy : e y <;> simp [Owner.resolve,hx,hy] at ran
    obtain ⟨rfl,rfl⟩ := ran
    rw [track] at tracked
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tracked
    cases eq
    refine ⟨List.nodup_cons.mpr ⟨by simp [cov.unique.mem_erase_iff,cov.names,hy],
      cov.unique.erase _⟩,fun z => ?_⟩
    have ne : x ≠ y := by intro eq; subst y; simp [hx] at hy
    by_cases a : z = x <;> by_cases b : z = y <;>
      simp_all [Owner.transfer,Owner.swap,cov.unique.mem_erase_iff,cov.names]
  | free x =>
    cases hx : e x <;> simp [Owner.resolve,hx] at ran
    obtain ⟨rfl,rfl⟩ := ran
    rw [track] at tracked
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tracked
    cases eq
    refine ⟨cov.unique.erase _,fun z => ?_⟩
    by_cases eq : z = x <;> simp [put,eq,cov.unique.mem_erase_iff,cov.names]
  | read x | write x _ =>
    cases hx : e x <;> simp [Owner.resolve,hx] at ran
    obtain ⟨rfl,rfl⟩ := ran
    rw [track] at tracked
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tracked
    cases eq
    exact cov

private theorem tracks_cover {e g : Owner.Env} {xs ys : List Nat} {ops : List Owner.Instr}
    {raw : List SHITalgebra.Op} (cov : Covers e xs) (ran : Owner.lower e ops = some (g,raw))
    (tracked : ops.foldlM track xs = some ys) : Covers g ys := by
  induction ops generalizing e xs raw with
  | nil =>
    simp [Owner.lower] at ran
    simp at tracked
    exact ran.1 ▸ tracked ▸ cov
  | cons i rest ih =>
    rw [Owner.lower] at ran
    obtain ⟨⟨m,a⟩,step,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,_⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [List.foldlM_cons] at tracked
    obtain ⟨_,one,next⟩ := Option.bind_eq_some_iff.mp tracked
    exact ih (track_covers cov step one) tail next

private theorem advance_ok {f g : Frame} {ops approved}
    (cov : Covers f.state.env f.live) (pass : f.advance ops = some (g,approved)) :
    Covers g.state.env g.live ∧ E.Member f.state (.block ops) g.state := by
  unfold Frame.advance at pass
  obtain ⟨⟨out,q⟩,built,more⟩ := Option.bind_eq_some_iff.mp pass
  cases q <;> try contradiction
  obtain ⟨live,tracked,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  refine ⟨?_,⟨_,built⟩⟩
  rw [E.build] at built
  obtain ⟨_,adv,eq⟩ := Option.bind_eq_some_iff.mp built
  cases eq
  have ev := Owner.Frame.advance_iff.mp adv
  unfold Owner.evalWith at ev
  obtain ⟨⟨_,_⟩,lower,rest⟩ := Option.bind_eq_some_iff.mp ev
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact tracks_cover cov lower tracked

-- Routes p k q 只用于证明。正常出口接 k，return 截断后段。
-- 两臂引用同一个 k，检查器不构造展开后的 q。
inductive Routes : Projection → E.Program → E.Program → Prop where
  | block : Routes (.block ops) k (.seq (.block ops) k)
  | ret : Routes (.exit .returned) k (.block [])
  | seq : Routes b k tail → Routes a tail q → Routes (.seq a b) k q
  | branch : Routes a k l → Routes b k r → Routes (.branch a b) k (.branch l r)

-- Fits p f h g 分别记录入口、最近循环的目标、正常后段的入口。
-- 不存在正常出口时 g 可以任取，跳转只承诺到达自己的目标。
-- 同一份结构证明可以观察完整帧，或只观察当前有绑定的名字。
def domain (f : E.State) (x : Owner.Name) := (f.env x).isSome

inductive FitsBy {α : Type} (view : E.State → α) : Projection → α → Option α → α → Prop where
  | block : E.Member f (.block ops) g → FitsBy view (.block ops) (view f) h (view g)
  | ret : FitsBy view (.exit .returned) (view Owner.Frame.start) h g
  | jump : d ≠ .returned → FitsBy view (.exit d) f (some f) g
  | seq : FitsBy view a f h m → FitsBy view b m h g → FitsBy view (.seq a b) f h g
  | branch : FitsBy view a f h g → FitsBy view b f h g → FitsBy view (.branch a b) f h g
  | loop : E.Member f (.block test) f → FitsBy view body (view f) (some (view f)) (view f) →
      FitsBy view (.loop test body) (view f) h (view f)

abbrev Fits := FitsBy (id : E.State → E.State)

private def Good {α : Type} (view : E.State → α) (p : Projection) (entry : Frame)
    (head fall : Option Frame) : Prop :=
  (∀ f, fall = some f → Covers f.state.env f.live) ∧
  ∀ g, (∀ f, fall = some f → view f.state = g) →
    FitsBy view p (view entry.state) (head.map (view ∘ Frame.state)) g

private theorem aligned_domain {f g : Frame} (left : Covers f.state.env f.live)
    (right : Covers g.state.env g.live) (fits : aligned f g = true) :
    domain f.state = domain g.state := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp fits
  have sub : f.live ⊆ g.live := fun x h =>
    (right.names x).mpr (List.all_eq_true.mp all x h)
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [domain,domain,← left.names,← right.names]
  refine ⟨fun h => sub h,fun h => ?_⟩
  by_cases mem : x ∈ f.live
  · exact mem
  · have bigger := (List.nodup_cons.mpr ⟨mem,left.unique⟩).length_le_of_subset
      (List.cons_subset.mpr ⟨h,sub⟩)
    simp [beq_iff_eq.mp len] at bigger
    omega

private theorem same_exit {f g : Frame} (left : Covers f.state.env f.live)
    (right : Covers g.state.env g.live) (fits : aligned f g = true)
    (slots : E.same f.state g.state g.live = true) : f.state = g.state := by
  apply Owner.Frame.same_frame _ (by simp)
  funext z
  by_cases h : z ∈ g.live
  · exact beq_iff_eq.mp (List.all_eq_true.mp slots z h)
  have absent := right.absent z h
  have missing : z ∉ f.live := by
    intro mem
    have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp fits).2 z mem
    simp [absent] at hit
  exact (left.absent z missing).trans absent.symm

private theorem test_identity {f g : E.State} {test : List Owner.Instr}
    (allowed : test.all (fun i => i matches .read _ | .write ..) = true)
    (ran : E.Member f (.block test) g) : f = g := by
  have empty : E.names (.block test) = [] := by
    simp only [E.names, List.flatMap_eq_nil_iff]
    intro i hi
    have h := List.all_eq_true.mp allowed i hi
    cases i <;> first | rfl | contradiction
  obtain ⟨_,built⟩ := ran
  apply (E.unchanged (E.verified built).1).mp
  rw [empty]
  rfl

private theorem guarded {b : Bool} {u : Unit} (pass : guard (b = true) = some u) :
    b = true := by
  cases b <;> simp_all [guard]

private def Joins {α : Type} (view : E.State → α) (strict : Prop) : Prop :=
  ∀ {f g : Frame}, Covers f.state.env f.live → Covers g.state.env g.live →
    aligned f g = true → (strict → E.same f.state g.state g.live = true) →
    view f.state = view g.state

private theorem verify_good {α : Type} (view : E.State → α) (strict : Prop)
    (join : Joins view strict) {p : Projection} {entry : Frame} {head : Option Frame} {r : Checked}
    (cov : Covers entry.state.env entry.live) (hc : ∀ h, head = some h → Covers h.state.env h.live)
    (pass : verify entry head p = some r) (route : strict → r.routed = true) : Good view p entry head r.fall := by
  induction p generalizing entry r head with
  | block ops =>
    rw [verify] at pass
    obtain ⟨⟨out,approved⟩,ok,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    obtain ⟨next,built⟩ := advance_ok cov ok
    refine ⟨by simpa using next,fun g target => ?_⟩
    rw [← target out rfl]
    exact .block built
  | exit dest =>
    cases dest with
    | returned =>
      rw [verify] at pass
      obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp pass
      cases eq
      have closed : entry.state = Owner.Frame.start := by
        apply Owner.Frame.same_frame _ (by simp)
        exact funext fun z => cov.absent z (by simp [List.isEmpty_iff.mp (guarded h)])
      refine ⟨by simp, fun g _ => ?_⟩
      rw [closed]
      exact .ret
    | stop | again =>
      rw [verify] at pass <;> try (intro eq; cases eq)
      obtain ⟨target,h,rest⟩ := Option.bind_eq_some_iff.mp pass
      obtain ⟨_,fits,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      have same := join (hc target h) cov (guarded fits) route
      refine ⟨by simp,fun g _ => ?_⟩
      rw [h,Option.map_some,Function.comp_apply,same]
      exact .jump (by intro eq; cases eq)
  | seq a b ia ib =>
    rw [verify] at pass
    obtain ⟨l,hl,t⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨m,mid,t⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨u,hu,eq⟩ := Option.bind_eq_some_iff.mp t
    cases eq
    have ga := ia cov hc hl (fun h => (Bool.and_eq_true_iff.mp (route h)).1)
    have gb := ib (ga.1 m mid) hc hu (fun h => (Bool.and_eq_true_iff.mp (route h)).2)
    exact ⟨gb.1,fun g target => .seq (ga.2 (view m.state) (by simp [mid])) (gb.2 g target)⟩
  | branch a b ia ib =>
    rw [verify] at pass
    obtain ⟨l,hl,t⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨u,hu,t⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨_,fits,eq⟩ := Option.bind_eq_some_iff.mp t
    cases eq
    simp only [Bool.and_eq_true, List.all_eq_true] at route
    have ga := ia cov hc hl (fun h => (route h).1.1)
    have gb := ib cov hc hu (fun h => (route h).1.2)
    let next := l.fall.toList ++ u.fall.toList
    let dest := branchTarget entry next
    have covered (f : Frame) (mem : f ∈ next) : Covers f.state.env f.live := by
      simp [next] at mem
      exact mem.elim (ga.1 f) (gb.1 f)
    have valid : Covers dest.state.env dest.live := by
      have first : Covers (next.headD entry).state.env (next.headD entry).live := by
        cases h : next with
        | nil => exact cov
        | cons f fs => exact covered f (by simp [h])
      simp only [dest,branchTarget]
      split
      · exact first
      · exact cov
    change Good view _ _ _ (if next.isEmpty then none else some dest)
    refine ⟨by split <;> simp [valid], fun g target => ?_⟩
    have onward (f : Frame) (inNext : f ∈ next) : view f.state = g := by
      have ne : next ≠ [] := by intro eq; simp [eq] at inNext
      have ha : next.all (aligned dest) = true := guarded fits
      rw [← join valid (covered f inNext) (List.all_eq_true.mp ha _ inNext) (fun h => (route h).2 _ inNext)]
      exact target dest (by simp [ne])
    exact .branch (ga.2 g fun f h => onward f (by simp [next,h]))
      (gb.2 g fun f h => onward f (by simp [next,h]))
  | loop test body ih =>
    rw [verify] at pass
    obtain ⟨_,allowed,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨top,_⟩,step,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨inner,run,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,fits,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨covered,built⟩ := advance_ok cov step
    have same := test_identity (guarded allowed) built
    have good := ih covered (by simpa using covered) run (fun h => (Bool.and_eq_true_iff.mp (route h)).1)
    have loopBody := good.2 (view top.state) (by
      intro out h
      have fit : inner.fall.all (aligned top) = true := guarded fits
      rw [h] at fit
      apply Eq.symm
      apply join covered (good.1 out h) fit
      intro st
      have slots := (Bool.and_eq_true_iff.mp (route st)).2
      rw [h] at slots
      exact slots)
    refine ⟨by simpa using covered, fun g target => ?_⟩
    rw [← target top rfl,same]
    exact .loop (f := top.state) (same ▸ built) loopBody

private theorem inspect_fits {α : Type} (view : E.State → α) (strict : Prop)
    (join : Joins view strict)
    {p : Projection} {r} (pass : inspect? p = some r) (route : strict → r.routed = true) :
    FitsBy view p (view Owner.Frame.start) none (view Owner.Frame.start) := by
  unfold inspect? at pass
  obtain ⟨result,checked,rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,closed,rest⟩ := Option.bind_eq_some_iff.mp rest
  have noFall : result.fall = none := by
    cases h : result.fall <;> simp_all [guard]
  have eq : result = r := by
    cases h : result.strict <;> rw [h] at rest
    · exact Option.some.inj rest
    · obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp rest
      exact Option.some.inj e
  subst r
  have good := verify_good view strict join initial (by simp) checked route
  exact good.2 _ (by simp [noFall])

theorem routesExits_fits {p : Projection} (ok : routesExits p = true) :
    Fits p Owner.Frame.start none Owner.Frame.start := by
  obtain ⟨_,pass,route⟩ := (Option.any_eq_true _ _).mp ok
  exact inspect_fits id True (fun a b c d => same_exit a b c (d trivial)) pass (fun _ => route)

theorem check_domain {p : Projection} (ok : check p = true) :
    FitsBy domain p (domain Owner.Frame.start) none (domain Owner.Frame.start) := by
  obtain ⟨r,pass⟩ := Option.isSome_iff_exists.mp (show (inspect? p).isSome = true by
    simpa [check,plan?] using ok)
  exact inspect_fits domain False (fun a b c _ => aligned_domain a b c) pass False.elim

private theorem Fits.route {p : Projection} {f g : E.State} {head : Option E.State}
    (ok : Fits p f head g) (noHead : head = none) (plain : loopFree p = true)
    (k : E.Program) (tail : E.Member g k Owner.Frame.start) :
    ∃ q, Routes p k q ∧ E.Member f q Owner.Frame.start := by
  induction ok generalizing k with
  | block hit => exact ⟨_,.block,E.seq_iff.mpr ⟨_,hit,tail⟩⟩
  | ret => exact ⟨_,.ret,⟨.block [],rfl⟩⟩
  | jump => contradiction
  | seq _ _ ia ib =>
    rw [loopFree,Bool.and_eq_true] at plain
    obtain ⟨_,rb,b⟩ := ib noHead plain.2 k tail
    obtain ⟨_,ra,a⟩ := ia noHead plain.1 _ b
    exact ⟨_,.seq rb ra,a⟩
  | branch _ _ ia ib =>
    rw [loopFree,Bool.and_eq_true] at plain
    obtain ⟨_,ra,a⟩ := ia noHead plain.1 k tail
    obtain ⟨_,rb,b⟩ := ib noHead plain.2 k tail
    exact ⟨_,.branch ra rb,E.branch_iff.mpr ⟨a,b⟩⟩
  | loop => simp [loopFree] at plain

theorem routesReturns_sound {p : Projection} (ok : routesReturns p = true) :
    ∃ q, Routes p (.block []) q ∧ q.check.isSome = true := by
  obtain ⟨valid,plain⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨q,link,member⟩ := (routesExits_fits valid).route rfl plain (.block []) ⟨.block [],rfl⟩
  exact ⟨q,link,E.Program.closed_iff.mpr member⟩

end Projection

end Accord
