import SHITalgebra.Derived.Algebra.Coverage

/-! 逐层分析循环。外层回放普通语句，遇到已经验证的循环时只使用它的依赖摘要。 -/
namespace SHITalgebra.E.Dep.Flow.Nested
open Renew (Cursor OK Cmd)
open Owner (Name)
open ReleaseOrder (Summary Tracks allows Covers demands guarantees providers)

-- 只在同一次分析、同一所有者帧下回放。不能把不带帧检查的缓存当作外部接口。
private inductive Memo where
  | block (ops : List Cmd) (order : Summary)
  | seq (a b : Memo)
  | branch (a b : Memo)
  | closed (header : Option Cursor) (order : Summary)

private def Memo.names : Memo → List Name
  | .block ops _ => E.names (.block (ops.map Cmd.instr))
  | .seq a b | .branch a b => a.names ++ b.names
  | .closed _ _ => []

private def Memo.order : Memo → Summary
  | .block _ d | .closed _ d => d
  | .seq a b => ReleaseOrder.seq a.order b.order
  | .branch a b => ReleaseOrder.branch a.order b.order

private def replay (s : Cursor) : Memo → Option Cursor
  | .block ops _ => Renew.run s ops
  | .seq a b => do replay (← replay s a) b
  | .branch a b => do return join (← replay s a) (← replay s b)
  | .closed none _ => some s
  | .closed (some t) d =>
    if included s t then some t
    else if compatibleWith s t (allows d) then some (join t s) else none

-- 不依赖分配来源的循环在回放时沿用外层表。无需保存首次入口。
private def Memo.parametric : Memo → Bool
  | .block ops _ => ops.all independentCmd
  | .seq a b | .branch a b => a.parametric && b.parametric
  | .closed t _ => t.isNone

private def summarize (m : Memo) (t : Cursor) : Memo :=
  .closed (if m.parametric then none else some t) (ReleaseOrder.loop m.order)

private theorem summarize_names (m : Memo) (t : Cursor) : (summarize m t).names = [] := rfl

private theorem summarize_parametric (m : Memo) (t : Cursor) :
    (summarize m t).parametric = m.parametric := by
  cases h : m.parametric <;> simp [summarize,h,Memo.parametric]

private theorem replay_self (m : Memo) (t : Cursor) : replay t (summarize m t) = some t := by
  cases h : m.parametric <;> simp [summarize,h,replay,show included t t = true from included_iff.mpr le_rfl]

-- 首轮已经覆盖回边时直接收束。否则只用本层留下来的内容重新验证候选入口。
private def close (s u : Cursor) (m : Memo) : Option Cursor := do
  guard (same s.frame u.frame m.names)
  if included u s then return s
  let t := if included s u then u else join s u
  let v ← replay t m
  guard (included v t)
  return t

private def inspect (s : Cursor) : Code → Option (Cursor × Memo)
  | .block ops => do
    let u ← Renew.run s ops
    return (u,.block ops (ReleaseOrder.scan s.frame.env (ops.map Cmd.instr)))
  | .seq a b => do
    let (u,l) ← inspect s a
    let (v,r) ← inspect u b
    return (v,.seq l r)
  | .branch a b => do
    let (u,l) ← inspect s a
    let (v,r) ← inspect s b
    guard (same u.frame v.frame (l.names ++ r.names))
    return (join u v,.branch l r)
  | .loop body => do
    let (u,m) ← inspect s body
    let t ← close s u m
    return (t,summarize m t)

def analyze (s : Cursor) (p : Code) : Option Cursor := (inspect s p).map Prod.fst

variable {s t u v : Cursor} {p : Code} {m : Memo}

-- 初次出口和任意成功回放的出口都与同一所有者分析对齐。
private structure Checked (s : Cursor) (p : Code) (u : Cursor) : Prop where
  good : OK u
  base : E.build s.frame p.program = some (u.frame,p.plan)
  safe : Safe s u p.plan

private structure Certified (s : Cursor) (p : Code) (u : Cursor) (m : Memo) : Prop where
  names : m.names = E.names p.program
  order : Tracks m.order s.frame.env u.frame.env p.plan
  param : m.parametric = independent p
  unrestricted : m.parametric = true → ∀ c p, allows m.order c p = true
  first : Checked s p u
  cover : Covers s u m.order
  again : ∀ {a b}, OK a → a.frame = s.frame → replay a m = some b →
    Checked a p b ∧ Covers a b m.order

private theorem Checked.frame (x : Checked s p u) (y : Checked t p v)
    (eq : s.frame = t.frame) : u.frame = v.frame := by
  have base := x.base
  rw [eq,y.base] at base
  exact (Prod.mk.inj (Option.some.inj base.symm)).1

private theorem checkedBlock {ops : List Cmd} (ok : OK s) (pass : Renew.run s ops = some u) :
    Checked s (.block ops) u :=
  ⟨(verified (p := .block ops) ok pass).1,(verified (p := .block ops) ok pass).2,
    sound (p := .block ops) ok pass⟩

private theorem Checked.seq {q : Code} (a : Checked s p u) (b : Checked u q v) :
    Checked s (.seq p q) v :=
  ⟨b.good,by simp [Code.program,Code.plan,E.build,a.base,b.base],a.safe.seq b.safe⟩

private theorem Checked.branch {q : Code} (a : Checked s p u) (b : Checked s q v)
    (eq : u.frame = v.frame) : Checked s (.branch p q) (join u v) := by
  have good := join_ok a.good b.good eq
  refine ⟨good,?_,a.safe.branch b.safe good eq⟩
  simp [Code.program,Code.plan,E.build,a.base,b.base,same,join,eq]

private theorem Checked.round (pass : Checked t p v) (ok : OK t)
    (eq : v.frame = t.frame) (le : obligations v ≤ obligations t) :
    Checked t (.loop p) t := by
  have body := pass.safe.widen ok eq (fun _ _ e => (obligations_le.mp le).1 _ e)
  refine ⟨ok,?_,body.loop ok⟩
  simp [Code.program,Code.plan,E.build,pass.base,eq,same]

private theorem Checked.restrict (pass : Checked t p u) (eq : s.frame = t.frame)
    (le : obligations s ≤ obligations t) : Checked s p u :=
  ⟨pass.good,by rw [eq]; exact pass.base,pass.safe.restrict eq le⟩

-- 验证一次回边，得到可反复使用的结论。每次使用只需同帧和义务包含。
private theorem close_checked (initial : OK s) (cert : Certified s p u m)
    (pass : close s u m = some t) :
    s.frame = t.frame ∧ included s t = true ∧ Checked t (.loop p) t ∧
      Covers t t (ReleaseOrder.loop m.order) := by
  obtain ⟨_,gate,more⟩ := Option.bind_eq_some_iff.mp pass
  have eq := (unchanged (E.verified cert.first.base).1).mp (by simpa [guard,cert.names] using gate)
  split at more
  · rename_i back
    cases more
    exact ⟨rfl,included_iff.mpr le_rfl,cert.first.round initial eq.symm (included_iff.mp back),
      cert.cover.repeatable⟩
  obtain ⟨v,ran,rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,gate,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  have info : let h := if included s u then u else join s u
              OK h ∧ s.frame = h.frame ∧ included s h = true := by
    dsimp only
    split
    · exact ⟨cert.first.good,eq,by assumption⟩
    · refine ⟨join_ok initial cert.first.good eq,rfl,included_iff.mpr ?_⟩
      rw [obligations_join eq]; exact le_sup_left
  obtain ⟨ok,frames,le⟩ := info
  obtain ⟨check,cover⟩ := cert.again ok frames.symm ran
  have same := (check.frame cert.first frames.symm).trans (eq.symm.trans frames)
  exact ⟨frames,le,check.round ok same (included_iff.mp (by simpa [guard] using gate)),
    cover.repeatable⟩

private theorem certified (initial : OK s) (pass : inspect s p = some (u,m)) :
    Certified s p u m := by
  induction p generalizing s u m with
  | block ops =>
    obtain ⟨_,one,done⟩ := Option.bind_eq_some_iff.mp pass
    cases done
    refine ⟨rfl,ReleaseOrder.block (Owner.Frame.advance_iff.mp (Renew.advanced initial one).1),
      rfl,ReleaseOrder.independent_all s.frame.env,checkedBlock initial one,
      ReleaseOrder.checked initial one,?_⟩
    intro a b ok eq hit
    refine ⟨checkedBlock ok hit,?_⟩
    simp only [Memo.order,← eq]
    exact ReleaseOrder.checked ok hit
  | seq a b ih jh =>
    obtain ⟨⟨mid,l⟩,one,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_,r⟩,two,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    have x := ih initial one
    have y := jh x.first.good two
    refine ⟨by simp [Memo.names,x.names,y.names,Code.program,E.names],
      x.order.chain y.order,
      by simp [Memo.parametric,independent,x.param,y.param],
      ?_,x.first.seq y.first,x.cover.chain y.cover,?_⟩
    · intro free c p
      simp only [Memo.parametric,Bool.and_eq_true] at free
      exact ReleaseOrder.seq_iff.mpr ⟨x.unrestricted free.1 c p,.inr (y.unrestricted free.2 c p)⟩
    intro a b ok eq hit
    obtain ⟨_,lpass,rpass⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨first,left⟩ := x.again ok eq lpass
    obtain ⟨last,right⟩ := y.again first.good (first.frame x.first eq) rpass
    exact ⟨first.seq last,left.chain right⟩
  | branch a b ih jh =>
    obtain ⟨⟨f,l⟩,one,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨g,r⟩,two,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,gate,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    have x := ih initial one
    have y := jh initial two
    have aligned := (same_iff (E.verified x.first.base).1 (E.verified y.first.base).1).mp
      (by simpa [guard,x.names,y.names] using gate)
    refine ⟨by simp [Memo.names,x.names,y.names,Code.program,E.names],
      x.order.choice (by rw [aligned]; exact y.order),
      by simp [Memo.parametric,independent,x.param,y.param],
      ?_,x.first.branch y.first aligned,x.cover.choice y.cover,?_⟩
    · intro free c p
      simp only [Memo.parametric,Bool.and_eq_true] at free
      exact ReleaseOrder.branch_iff.mpr ⟨x.unrestricted free.1 c p,y.unrestricted free.2 c p⟩
    intro a b ok eq hit
    obtain ⟨_,lpass,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,rpass,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨first,left⟩ := x.again ok eq lpass
    obtain ⟨second,right⟩ := y.again ok eq rpass
    exact ⟨first.branch second
      ((first.frame x.first eq).trans (aligned.trans (second.frame y.first eq).symm)),
      left.choice right⟩
  | loop body ih =>
    obtain ⟨⟨mid,memo⟩,one,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,closed,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    have cert := ih initial one
    obtain ⟨frames,le,proof,cover⟩ := close_checked initial cert closed
    obtain ⟨_,gate,_⟩ := Option.bind_eq_some_iff.mp closed
    have balanced := (unchanged (E.verified cert.first.base).1).mp
      (by simpa [guard,cert.names] using gate)
    have path := cert.order
    rw [← balanced] at path
    have order := path.repeatable
    refine ⟨summarize_names ..,by rw [← frames]; exact order,
      (summarize_parametric ..).trans cert.param,
      fun free => cert.unrestricted ((summarize_parametric ..).symm.trans free),
      proof.restrict frames (included_iff.mp le),cover.restrict le,?_⟩
    intro a b ok eq hit
    unfold summarize at hit
    split at hit
    · rename_i simple
      change some a = some b at hit
      cases hit
      have base := proof.base
      rw [← frames,← eq] at base
      have ran := rebind_loop (p := body) ok (cert.param.symm.trans simple) base
      exact ⟨⟨ok,base,sound ok ran⟩,
        fun c p edge _ => ⟨cert.unrestricted simple c p,.inr edge⟩⟩
    simp only [replay] at hit
    split at hit
    · cases hit
      exact ⟨proof.restrict (eq.trans frames) (included_iff.mp (by assumption)),
        cover.restrict (by assumption)⟩
    split at hit
    · rename_i guardOk
      cases hit
      have edge := (compatibleWith_iff.mp guardOk).2
      have sameFrame := eq.trans frames
      refine ⟨⟨join_ok proof.good ok sameFrame.symm,
        by rw [sameFrame]; exact proof.base,proof.safe.extendLinks ok proof.good sameFrame ?_⟩,
        cover.extend guardOk⟩
      intro h xs full v k c parent _ _ seen result mem fresh keep
      rw [frames] at order
      have child := ok.current mem
      have live := ok.valid mem child
      rw [sameFrame] at child live
      exact order.kept seen (Owner.Frame.advance_iff.mp result.advance)
        child live (edge mem fresh) keep
    · contradiction

theorem verified (initial : OK s) (pass : analyze s p = some u) :
    OK u ∧ E.build s.frame p.program = some (u.frame,p.plan) ∧ Safe s u p.plan := by
  obtain ⟨⟨_,_⟩,ran,rfl⟩ := Option.map_eq_some_iff.mp pass
  have h := (certified initial ran).first
  exact ⟨h.good,h.base,h.safe⟩

-- 暴露分析结果与顺序摘要。回放仍只作为同一次分析内的关系使用。
def describe (s : Cursor) (p : Code) : Option (Cursor × Summary) :=
  (inspect s p).map fun (u,m) => (u,m.order)

theorem coverage {d : Summary} (initial : OK s) (pass : describe s p = some (u,d)) :
    analyze s p = some u ∧ Covers s u d := by
  obtain ⟨⟨_,_⟩,ran,eq⟩ := Option.map_eq_some_iff.mp pass
  cases eq
  exact ⟨by simp [analyze,ran],(certified initial ran).cover⟩

-- 对比顺序摘要与回放是否成功。只返回判决，私有记录不会离开本次检查。
def replayProbe (s : Cursor) (p : Code) (a : Cursor) : Option (Summary × Bool) := do
  let (_,m) ← inspect s p
  return (m.order,(replay a m).isSome)

def Replays (s : Cursor) (p : Code) (a b : Cursor) : Prop :=
  ∃ t m, inspect s p = some (t,m) ∧ replay a m = some b

theorem replay_safe {a b : Cursor} (initial : OK s) (ok : OK a) (eq : a.frame = s.frame)
    (pass : Replays s p a b) : OK b ∧ Safe a b p.plan := by
  obtain ⟨_,_,ran,hit⟩ := pass
  have proof := ((certified initial ran).again ok eq hit).1
  exact ⟨proof.good,proof.safe⟩

-- 下式只刻画回放能否得到出口。复用安全结论还需 replay_safe 的合法入口与同帧条件。
theorem replay_iff {a : Cursor} {d : Summary} (initial : OK s)
    (pass : describe s (.loop p) = some (t,d))
    (distinct : ∀ ⦃c r⦄, (c,r) ∈ a.links → c ≠ r) :
    (∃ b, Replays s (.loop p) a b) ↔
      (independent p = true ∨ providers t ⊆ providers a) ∧ demands a ⊆ guarantees d := by
  obtain ⟨⟨_,m⟩,ran,eq⟩ := Option.map_eq_some_iff.mp pass
  cases eq
  have reuse (b : Cursor) : Replays s (.loop p) a b ↔ replay a m = some b := by
    constructor
    · rintro ⟨_,_,other,hit⟩
      cases Option.some.inj (other.symm.trans ran)
      exact hit
    · exact fun hit => ⟨_,_,ran,hit⟩
  simp only [reuse]
  obtain ⟨⟨_,memo⟩,one,more⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,closed,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  have cert := certified initial one
  have base := (close_checked initial cert closed).2.2.2
  rw [← cert.param]
  cases free : memo.parametric with
  | true =>
    have universal : demands a ⊆ guarantees (ReleaseOrder.loop memo.order) := by
      rintro ⟨c,r⟩ _
      exact cert.unrestricted free c r
    simp [summarize,free,replay,Memo.order,universal]
  | false =>
    simp only [summarize,free,Bool.false_eq_true,ite_false,Memo.order,replay,false_or]
    rw [← base.compatible distinct]
    split
    · rename_i le
      have accept := (compatibleWith_iff (allow := allows (ReleaseOrder.loop memo.order))).mpr
        ⟨(obligations_le.mp (included_iff.mp le)).2,fun _ _ edge fresh =>
          (fresh ((obligations_le.mp (included_iff.mp le)).1 _ edge)).elim⟩
      simp [accept]
    · by_cases hit : compatibleWith a t (allows (ReleaseOrder.loop memo.order)) = true <;>
        simp [hit]

-- 成功循环的摘要在自己的出口上回放不改变表。若它与原入口互相覆盖，close 已选回原入口。
private theorem closed_form (initial : OK s) (pass : analyze s (.loop p) = some t) :
    (∃ q, inspect s (.loop p) = some (t,q) ∧ q.names = [] ∧ replay t q = some t) ∧
    included s t = true ∧
    (included t s = true → s = t) := by
  obtain ⟨⟨_,_⟩,ran,rfl⟩ := Option.map_eq_some_iff.mp pass
  have detail := ran
  obtain ⟨⟨u,m⟩,one,more⟩ := Option.bind_eq_some_iff.mp detail
  obtain ⟨_,closed,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  have cert := certified initial one
  obtain ⟨_,le,_⟩ := close_checked initial cert closed
  refine ⟨⟨_,ran,summarize_names ..,replay_self ..⟩,le,?_⟩
  obtain ⟨_,gate,more⟩ := Option.bind_eq_some_iff.mp closed
  have eq := (unchanged (E.verified cert.first.base).1).mp (by simpa [guard,cert.names] using gate)
  split at more
  · cases more; exact fun _ => rfl
  rename_i notCovered
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp more
  cases last
  intro back
  apply False.elim
  apply notCovered
  split at back
  · exact back
  · exact included_iff.mpr ((join_le eq).mp (included_iff.mp back)).2

theorem wrap (initial : OK s) (pass : analyze s (.loop p) = some t) :
    analyze s (.loop (.loop p)) = some t := by
  obtain ⟨⟨q,ran,names,again⟩,le,back⟩ := closed_form initial pass
  rw [analyze,inspect,ran]
  by_cases eq : included t s = true
  · have sameTable := back eq
    subst t
    simp [close,guard,same,names,eq]
  · simp [close,guard,same,names,le,eq,again,
      show included t t = true from included_iff.mpr le_rfl]

def nest (p : Code) : Nat → Code
  | 0 => .loop p
  | n+1 => .loop (nest p n)

theorem nest_same (initial : OK s) (pass : analyze s (.loop p) = some t) (n : Nat) :
    analyze s (nest p n) = some t := by
  induction n with
  | zero => exact pass
  | succ n ih =>
    cases n with
    | zero => exact wrap initial pass
    | succ => exact wrap initial ih

-- 严格平衡已通过时，保留整个结构化程序原有的出口，连列表顺序也相同。
theorem preserves (initial : OK s) (pass : build s p = some u) : analyze s p = some u := by
  suffices ∃ m, inspect s p = some (u,m) by
    obtain ⟨_,eq⟩ := this
    simp [analyze,eq]
  induction p generalizing s u with
  | block ops =>
    exact ⟨.block ops (ReleaseOrder.scan s.frame.env (ops.map Cmd.instr)),
      by simp [inspect,show Renew.run s ops = some u from pass]⟩
  | seq a b ih jh =>
    obtain ⟨_,first,last⟩ := seq_iff.mp pass
    obtain ⟨l,one⟩ := ih initial first
    obtain ⟨r,two⟩ := jh (Flow.verified initial first).1 last
    exact ⟨.seq l r,by simp [inspect,one,two]⟩
  | branch a b ih jh =>
    obtain ⟨_,_,first,last,eq,rfl⟩ := (branch_iff initial).mp pass
    obtain ⟨l,one⟩ := ih initial first
    obtain ⟨r,two⟩ := jh initial last
    exact ⟨.branch l r,by simp [inspect,one,two,guard,same,eq]⟩
  | loop body ih =>
    obtain ⟨rfl,v,bodyPass,balanced⟩ := (loop_iff initial).mp pass
    obtain ⟨m,one⟩ := ih initial bodyPass
    obtain ⟨eq,sets⟩ := balanced_iff.mp balanced
    have back : included v u = true := included_iff.mpr sets.ge
    exact ⟨summarize m u,by simp [inspect,one,close,guard,same,eq,back]⟩

end SHITalgebra.E.Dep.Flow.Nested
