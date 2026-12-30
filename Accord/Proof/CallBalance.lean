import Accord.Proof.CallDemand
import Accord.Proof.TypeEquality

/-! 直接对 leave 的两个循环归纳。按实际形参顺序处理消耗和写回，
    再按布局接收资源列。名字可以复用，不把写回当作又创建一份所有权。 -/
namespace Accord.NameBalance
open Run SHITalgebra Physical

private def bounded (f : Frame) := ∀ i, f.width ≤ i → f.env i = none

private def Done (f g : Frame) (xs : List Owner.Instr) := bounded g ∧ Steps f g xs

private def inputs (args : List Input.Arg) :=
  (args.filterMap Passing.effect).map Projection.Replay.eraseHint

private abbrev Args := Frame × List Nat × List Nat × List Nat × Std.Legacy.Range

private theorem args_loop {xs : List Input.Arg} {k : Input.Arg → Args → Check (ForInStep Args)}
    {p r : Args} {start stop : Nat} (ok : forIn xs p k = .ok r)
    (len : start + xs.length = stop) (idx : p.2.2.2.2 = [start:stop])
    (bound : bounded p.1) (ready : Needs p.1 (inputs xs))
    (next : ∀ m x (u : Args) j tail t, Std.Stream.next? u.2.2.2.2 = some (j,tail) →
      bounded u.1 → (m.heap → count u.1 x = 1) → k (m,x) u = .ok t →
      ∃ v, t = .yield v ∧ v.2.2.2.2 = tail ∧ Done u.1 v.1 (inputs [(m,x)])) :
    Done p.1 r.1 (inputs xs) := by
  induction xs generalizing p start with
  | nil => rw [List.forIn_nil] at ok; cases ok; exact ⟨bound,.same rfl rfl⟩
  | cons arg xs ih =>
    obtain ⟨m,x⟩ := arg
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := bind_ok ok
    have step : Std.Stream.next? p.2.2.2.2 = some (start,[start+1:stop]) := by
      rw [idx]; change (if start < stop then _ else _) = _
      rw [ite_eq_left (by simp at len; omega : start < stop)]
    have present (own : m.heap) : count p.1 x = 1 := by
      cases m <;> first | contradiction | (apply Needs.first ready; rfl)
    obtain ⟨v,rfl,stream,b,first⟩ := next m x p _ _ t step bound present one
    have split : inputs ((m,x)::xs) = inputs [(m,x)] ++ inputs xs := by
      cases m <;> rfl
    rw [split] at ready ⊢
    have last := ih (p := v) (start := start+1) rest (by simp at len; omega)
      stream b (ready.right first)
    exact ⟨last.1,first.append last.2⟩

private abbrev Fields := Frame × List Nat × List Nat × List (Nat × Ty)

private theorem fields_loop {xs : List (Nat × Ty)} {k : Nat × Ty → Fields → Check (ForInStep Fields)}
    {p r : Fields} (ok : forIn xs p k = .ok r) (same : ResultPorts.sameTypes xs p.2.2.2)
    (bound : bounded p.1) (ready : (columns p.2.2.2).Nodup)
    (blank : ∀ x ∈ columns p.2.2.2, count p.1 x = 0)
    (next : ∀ src ty (u : Fields) x other tail t,
      Std.Stream.next? u.2.2.2 = some ((x,other),tail) → ty.resource = other.resource →
      bounded u.1 → (ty.resource → count u.1 x = 0) → k (src,ty) u = .ok t →
      ∃ v, t = .yield v ∧ v.2.2.2 = tail ∧ Done u.1 v.1 (if ty.resource then [born x] else [])) :
    Done p.1 r.1 ((columns p.2.2.2).map born) := by
  induction xs generalizing p with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    cases e : r.2.2.2 with
    | nil => exact ⟨bound,.same rfl rfl⟩
    | cons => simp [ResultPorts.sameTypes,e] at same
  | cons hd xs ih =>
    obtain ⟨src,ty⟩ := hd
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := bind_ok ok
    cases e : p.2.2.2 with
    | nil => simp [ResultPorts.sameTypes,e] at same
    | cons field ys =>
      obtain ⟨x,other⟩ := field
      simp only [ResultPorts.sameTypes,Ty.beq_list_iff,e,List.map_cons,List.cons.injEq] at same
      have eq := congrArg Ty.resource same.1
      have first : Std.Stream.next? p.2.2.2 = some ((x,other),ys) := by rw [e]; rfl
      have cols : columns p.2.2.2 = (if ty.resource then [x] else []) ++ columns ys := by
        rw [e]; cases h : ty.resource <;> simp [columns,← eq,h]
      rw [cols] at blank ready
      obtain ⟨v,rfl,stream,b,hit⟩ := next src ty p _ _ _ _ first eq bound
        (fun yes => blank x (by simp [yes])) one
      have after (i) (mem : i ∈ columns ys) : count v.1 i = 0 := by
        rw [hit,blank i (by simp [mem])]
        cases own : ty.resource
        · simp [net]
        · simp [own] at ready
          have ne : i ≠ x := by rintro rfl; exact ready.1 mem
          simp [net,born,change,unit,ne]
      have last := ih (p := v) rest (by rw [stream,ResultPorts.sameTypes,Ty.beq_list_iff]; exact same.2) b
        (by rw [stream]; exact (List.nodup_append.mp ready).2.1)
        (by rw [stream]; exact after)
      rw [stream] at last
      rw [e] at cols
      rw [cols]
      cases own : ty.resource
      · simp only [own,Bool.false_eq_true,↓reduceIte] at hit
        exact ⟨last.1,hit.append last.2⟩
      · simp only [own,ite_true] at hit
        exact ⟨last.1,hit.append last.2⟩

private theorem result_types {a b}
    (layout : ResultPorts.compatible a b) :
    ResultPorts.sameTypes (a.getD []) (b.getD []) := by
  cases a <;> cases b <;> first | contradiction | rfl | exact layout

private theorem beyond {f : Frame} (h : bounded f) {i x : Nat} {s : Option Nat}
    (big : max f.width (x + 1) ≤ i) : put f.env x s i = none := by
  simp [put,show i ≠ x by omega,h i (by omega)]

private theorem resumed {a b f out : Frame} {ps hs} (ok : resume a b f ps hs = .ok out)
    (limit : bounded f) : Steps f out [] := by
  unfold resume at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  obtain ⟨⟨⟩,_,last⟩ := bind_ok rest
  cases last
  apply Steps.same
  · split
    · funext i
      simp [compact,Array.getElem?_range]
      split
      · rfl
      · exact (limit i (by omega)).symm
    · rfl
  · split <;> rfl

private def outputs (dst : Option Nat) (fields : Option (List (Nat × Ty))) :=
  (dst.toList ++ columns (fields.getD [])).map born

private theorem last_name {f g : Frame} {xs : List Nat} {x : Nat} (step : Steps f g (xs.map born))
    (clear : count f x = 0) (ne : x ∉ xs) : g.env x = none := by
  apply (count_zero _).1
  rw [step,net_births,clear,List.count_eq_zero_of_not_mem ne]
  rfl

private theorem reported {f g r : Frame} {args : List Input.Arg} {ids : List Nat} {x s}
    (params : Steps f g (inputs args)) (fields : Steps g r (ids.map born))
    (free : count g x = 0) (other : x ∉ ids) :
    Steps f {r with env := put r.env x (some s), width := max r.width (x+1)}
      (inputs args ++ (x :: ids).map born) := by
  intro i
  have dst := last_name fields free other
  simp only [count,add_mark dst]
  have a := params i
  have b := fields i
  rw [net_append,List.map_cons,net_cons]
  simp only [born,change,count] at a b ⊢
  omega

private theorem leave_steps {a b out : Frame} {args : List Input.Arg} {output target fields}
    (ha : Within a) (fits : Option.isSome target = Option.isSome output)
    (need : Needs a (inputs args ++ outputs target fields))
    (ok : leave a b args output target fields = .ok out) :
    Steps a out (inputs args ++ outputs target fields) := by
  by_cases layout : ResultPorts.compatible b.bundle fields = true
  case neg => simp only [leave,layout] at ok; contradiction
  simp only [leave,layout,↓reduceIte] at ok
  obtain ⟨u,one,rest⟩ := bind_ok ok
  have argsOK := args_loop (start := 0) (stop := args.length) one (by simp) rfl ha.names need.left (by
    intro m x p j tail t next bound oneName hit
    dsimp only at hit
    rw [next] at hit
    clear ok one rest
    cases m <;> simp (config := {ground := true}) only [Passing.heap, Passing.exclusive,
      Bool.true_and,Bool.false_and,Bool.false_eq_true, ↓reduceIte] at hit oneName ⊢
    all_goals
      repeat' first | contradiction | split at hit
      all_goals cases hit; refine ⟨_,rfl,rfl,?_,?_⟩
      all_goals first
        | exact bound
        | exact (fun _ hi => beyond bound hi)
        | (intro i hi; simp [put,bound i hi])
        | exact Steps.same rfl rfl
        | exact Delta.single (reset (oneName trivial) rfl rfl)
        | (apply replaced (oneName trivial); first | exact .inr ⟨rfl,rfl⟩ | exact .inl ⟨_,rfl,rfl⟩))
  have params : Steps a u.1 (inputs args) := argsOK.2
  obtain ⟨dist,empty⟩ := (need.right params).receivers
  rw [List.nodup_append] at dist
  obtain ⟨v,two,last⟩ := bind_ok rest
  have result := fields_loop two (result_types layout) argsOK.1 dist.2.1
    (fun x mem => empty x (List.mem_append_right _ mem)) (by
      intro src ty p dst other tail t next eq bound blank hit
      clear ok one rest two last
      dsimp only at hit
      rw [next] at hit
      dsimp only at hit
      split at hit
      · rename_i own
        have fresh := (count_zero (blank own)).1
        simp only [own,ite_true]
        repeat' first | contradiction | split at hit
        all_goals cases hit; refine ⟨_,rfl,rfl,?_,?_⟩
        all_goals first
          | exact bound
          | exact (fun _ h => beyond bound h)
          | (apply Delta.single; apply vacant_new (f := p.1) <;> rfl)
          | (rename_i slot _
             apply Delta.single
             apply allocated (s := slot) (x := dst) (f := p.1) <;> first | rfl | exact fresh)
      · rename_i scalar
        simp only [scalar]
        repeat' first | contradiction | split at hit
        all_goals cases hit; exact ⟨_,rfl,rfl,bound,.same rfl rfl⟩)
  clear ok one rest two
  cases target <;> cases output <;> simp at fits
  · have first : Steps a v.1 (inputs args ++ outputs none fields) :=
      params.append result.2
    repeat' first | contradiction | split at last
    all_goals
      first
      | (obtain ⟨_,_,done⟩ := bind_ok last; cases done; exact first)
      | (have done := resumed last result.1
         exact fun i => by rw [done,net_nil,Int.add_zero]; exact first i)
  · rename_i dst src
    have blank := empty dst (by simp)
    have unique : dst ∉ columns (fields.getD []) := by
      intro mem
      exact dist.2.2 dst (by simp) dst mem rfl
    simp only [Option.isSome_some,Bool.or_true,Bool.true_or,Bool.not_true,
      Bool.false_eq_true,↓reduceIte] at last
    repeat' first | contradiction | split at last
    all_goals
      rename_i slot _
      have done := resumed last (fun _ h => beyond result.1 h)
      have step := reported params result.2 blank unique (s := slot)
      exact fun i => by rw [done,net_nil,Int.add_zero]; exact step i

variable {ps : Array Procedure} {d : Nat} {run : Evaluator} {root f g : Frame}

/-- 闭包值归还到值栈。执行闭包或只生成部分应用都不增减调用者的名字。 -/
theorem applied {t n} (ok : executeOp ps d run f (.apply t n) = .ok g) : Steps f g [] := by
  simp only [executeOp] at ok
  obtain ⟨⟨args,r⟩,read,rest⟩ := bind_ok ok
  obtain ⟨⟨v,caller⟩,popped,last⟩ := bind_ok rest
  rw [pop_shape popped,popArgs_shape read] at last
  clear ok rest
  cases v <;> dsimp only at last
  all_goals
    repeat' first
    | contradiction
    | (cases last; exact Steps.same rfl rfl)
    | split at last
    | (obtain ⟨_,_,more⟩ := bind_ok last; clear last; revert more; intro last)

open Projection

/-- 直接调用。名字的占用要求取自投影回放，布局与形参处理取自实际执行。 -/
theorem invoked {t args target fields slots a b ys}
    (hf : Within f)
    (ok : executeOp ps d run f (.invoke t args target fields slots) = .ok g)
    (fit : (Op.invoke t args target fields slots).exactHandoff)
    (ran : Replay.run a (Op.invoke t args target fields slots).effects = some (b,ys))
    (agree : Aligned f a (Op.invoke t args target fields slots).effects) :
    Steps f g (Op.invoke t args target fields slots).effects := by
  have need := needs ran agree
  change (Op.invoke t args target fields slots).effects.map Replay.eraseHint =
    inputs args ++ outputs target fields at fit
  rw [fit] at need
  refine Steps.ofHints fit ?_
  simp only [executeOp] at ok
  split at ok
  all_goals try contradiction
  split at ok
  all_goals try contradiction
  next contract =>
    simp only [Bool.and_eq_true, beq_iff_eq] at contract
    have consistent := contract.2
    split at ok
    · contradiction
    obtain ⟨⟨caller,child⟩,entered,rest⟩ := bind_ok ok
    have same := (enter_mixed entered).1
    obtain ⟨host,_,rest'⟩ := bind_ok rest
    cases host <;> dsimp only at rest'
    all_goals
      obtain ⟨_,_,leave'⟩ := bind_ok rest'
      obtain ⟨landed,back,stamp⟩ := bind_ok leave'
      cases stamp
      rw [same] at back
      exact leave_steps (a := {f with stack := caller.stack}) (out := landed)
        ⟨hf.names,hf.data,hf.epochs⟩ consistent need back

/-- 普通指令与闭包不需要调用点前提。直接调用只要求自己的入参与返回名对齐。 -/
theorem instruction {op a b ys}
    (hf : Tracked root f) (ok : executeOp ps d run f op = .ok g)
    (fit : op.exactHandoff) (ran : Replay.run a op.effects = some (b,ys))
    (agree : ∀ t args target fields slots, op = .invoke t args target fields slots →
      Aligned f a op.effects) : Steps f g (resident op) := by
  by_cases basic : ordinary op
  · exact (hf.local_exact basic ok).2 fit
  cases op <;> try exact absurd rfl basic
  case apply => exact applied ok
  case invoke => exact invoked hf.toWithin ok fit ran (agree _ _ _ _ _ rfl)

end Accord.NameBalance
