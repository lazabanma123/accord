import Accord.Interpreter.Memory
import SHITalgebra.Derived.Borrow.SharedAlias

/-! 共享实参的批量交接，以及把共享形参的读取映回暂停帧。
    形参和实参属于不同名字表。只查一次链接，允许多个形参指向同一个实参。 -/

namespace Accord.Run
open SHITalgebra

variable {f : Frame} {x y s t : Nat}

def pairFrame (f : Frame) (s t : Nat) : Frame :=
  {exec := f.exec, trees := f.trees, pending := f.pending, heap := f.heap, width := max f.width 3
   changes := f.changes
   env := put (put (put Owner.empty 0 (some 0)) 1 (some s)) 2 (some t)}

-- 两个活跃堆参数按实际槽号查冲突，名字相同只是同槽的一种情况。
theorem enter_pair {a b : Passing} (ha : a.heap) (hb : b.heap)
    (root : f.env 0 = some 0) (vx : x ∉ f.vacant) (vy : y ∉ f.vacant)
    (src : f.env x = some s) (dst : f.env y = some t) :
    enter f [(a,x),(b,y)] true =
      if s == t && (a.exclusive || b.exclusive) then .error "ALIAS: 独占实参槽重叠"
      else .ok (f,pairFrame f s t) := by
  have first : Std.Stream.next? (Std.toStream [:2]) = some (0,Std.toStream [1:2]) := rfl
  have last : Std.Stream.next? (Std.toStream [1:2]) = some (1,Std.toStream [2:2]) := rfl
  have notVal (m : Passing) (h : m.heap) : (m == .value) = false := by
    cases m <;> first | rfl | contradiction
  simp [enter,popArgs,root,vx,vy,src,dst,ha,hb,first,last,notVal a ha,notVal b hb]
  split <;> rfl

abbrev Ports := Owner.SharedAlias.Links

-- 只约束链接指向的实例。其余槽不必有相同载荷。
structure SharedInputs (caller child : Frame) (ports : Ports) : Prop extends Within child where
  binding : ∀ i x, ports.lookup i = some x →
    ∃ s, caller.env x = some s ∧ child.env i = some s ∧ i ∉ child.vacant ∧
      child.heap.data s = caller.heap.data s ∧ child.heap.epoch s = caller.heap.epoch s

-- 子帧中的名字从 1 开始。链接保留原顺序，两个形参可指向同一实参。
def sharedPorts (xs : List Nat) (offset : Nat := 0) : Ports :=
  (xs.zipIdx (offset+1)).map Prod.swap

theorem sharedPorts_lookup (xs : List Nat) (j : Nat) :
    (sharedPorts xs).lookup (j+1) = xs[j]? := by
  suffices ∀ i, (sharedPorts xs i).lookup (i+j+1) = xs[j]? by simpa using this 0
  induction xs generalizing j with
  | nil => simp [sharedPorts]
  | cons x xs ih =>
    intro i
    cases j with
    | zero => simp [sharedPorts]
    | succ j =>
      simp [sharedPorts,List.lookup_cons,
        show (i+(j+1) == i) = false from beq_eq_false_iff_ne.mpr (by omega)]
      rw [show i+(j+1)+1 = i+1+j+1 by omega]
      exact ih j (i+1)

private def bindNames (f : Frame) (env : Owner.Env) (offset : Nat) : List Nat → Owner.Env
  | [] => env
  | x :: xs => bindNames f (put env (offset+1) (f.env x)) (offset+1) xs

private theorem bindNames_outside (xs : List Nat) (env : Owner.Env) (i j : Nat)
    (h : j ≤ i ∨ i + xs.length < j) : bindNames f env i xs j = env j := by
  induction xs generalizing env i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [bindNames,ih _ _ (by omega)]
    exact ite_eq_right (by omega)

private theorem bindNames_at (xs : List Nat) (env : Owner.Env) (i j : Nat)
    (hit : (sharedPorts xs i).lookup j = some x) :
    x ∈ xs ∧ bindNames f env i xs j = f.env x := by
  induction xs generalizing env i with
  | nil => contradiction
  | cons y xs ih =>
    rw [bindNames]
    by_cases eq : j = i+1
    · subst j
      simp [sharedPorts] at hit
      rw [bindNames_outside _ _ _ _ (by omega)]
      simp [put,hit]
    · simp [sharedPorts, List.lookup_cons,show (j == i+1) = false from beq_eq_false_iff_ne.mpr eq] at hit
      obtain ⟨mem,eq⟩ := ih (put env (i+1) (f.env y)) (i+1) hit
      exact ⟨List.mem_cons_of_mem _ mem,eq⟩

-- 这里只记录 enter 的循环状态，子帧的其余字段保持原样。
private abbrev SharedState := List Value × Frame × List (Nat × Passing) × Std.Legacy.Range

private theorem sharedFold (xs : List Nat) (i stop : Nat) (child : Frame)
    (ss : List (Nat × Passing)) (step : Passing × Nat → SharedState → Check (ForInStep SharedState))
    (fit : i + xs.length = stop)
    (active : ∀ x ∈ xs, x ∉ f.vacant ∧ ∃ s, f.env x = some s)
    (seen : ∀ v ∈ ss, v.2 = .shared)
    (each : ∀ x s, x ∉ f.vacant → f.env x = some s →
        ∀ j, j < stop → ∀ g slots, (∀ v ∈ slots, v.2 = Passing.shared) →
          step (.shared,x) ([],g,slots,[j:stop]) =
            .ok (.yield ([],{g with env := put g.env (j+1) (some s)},(s,.shared)::slots,[j+1:stop]))) :
    (do let r ← forIn (xs.map (Passing.shared,·)) ([],child,ss,[i:stop]) step
        pure (f,r.2.1)) = .ok (f,{child with env := bindNames f child.env i xs}) := by
  induction xs generalizing i child ss with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨live,s,src⟩ := active x (by simp)
    simp only [List.length_cons] at fit
    rw [List.map_cons,List.forIn_cons,each x s live src i (by omega) _ _ seen,bindNames,src]
    exact ih (i+1) _ _ (by omega) (fun y mem => active y (List.mem_cons_of_mem _ mem))
      (by simp; exact fun a b => seen (a,b))

private theorem bindShared_ok {α β} (v : α) (k : α → Check β) :
    ((Except.ok v : Check α) >>= k) = k v := rfl

private def sharedFrame (f : Frame) (xs : List Nat) : Frame :=
  {exec := f.exec, trees := f.trees, pending := f.pending, heap := f.heap,
   changes := f.changes, width := max f.width (xs.length+1),
   env := bindNames f (put Owner.empty 0 (some 0)) 0 xs}

private theorem enter_shared_frame (xs : List Nat) (root : f.env 0 = some 0)
    (active : ∀ x ∈ xs, x ∉ f.vacant ∧ ∃ s, f.env x = some s) :
    enter f (xs.map (Passing.shared,·)) true = .ok (f,sharedFrame f xs) := by
  have count : ((xs.map (Passing.shared,·)).countP (·.1 == Passing.value)) = 0 := by
    simp [List.countP_eq_zero,show (Passing.shared == Passing.value) = false by rfl]
  have popped : popArgs f 0 = .ok ([],f) := by simp [popArgs]; rfl
  simp only [enter,count,popped,List.length_map,root,beq_self_eq_true,↓reduceIte,bindShared_ok]
  refine sharedFold xs 0 xs.length _ [] _ (by simp) active (by simp) ?_
  intro x s vx src j hj g slots seen
  have next : Std.Stream.next? [j:xs.length] = some (j,[j+1:xs.length]) := by
    change (if j < xs.length then _ else _) = _
    rw [ite_eq_left hj]
  have safe : (slots.any (fun v => v.1 == s && (v.2.exclusive || Passing.shared.exclusive))) = false := by
    apply List.any_eq_false.mpr
    intro v mem
    simp [seen v mem,Passing.exclusive]
  simp only [next, Passing.heap,↓reduceIte, src, safe, show f.vacant.contains x = false by simpa using vx]
  rfl

/-- 共享实参不要求互异。入口保留调用帧与整份堆，子帧用形参位置访问实参。
    未激活的枚举占位不提供可读对象，故只在实参均已绑定时建立此关系。 -/
theorem enter_shared_many (xs : List Nat) (bound : Within f) (root : f.env 0 = some 0)
    (active : ∀ x ∈ xs, x ∉ f.vacant ∧ ∃ s, f.env x = some s) :
    ∃ child, enter f (xs.map (Passing.shared,·)) true = .ok (f,child) ∧
      SharedInputs f child (sharedPorts xs) ∧ child.heap = f.heap ∧ child.trees = f.trees ∧
      child.env 0 = some 0 ∧
      child.stack = [] ∧ child.vacant = [] ∧
      child.exec = f.exec ∧ child.pending = f.pending := by
  refine ⟨sharedFrame f xs,enter_shared_frame xs root active,?_,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  · refine ⟨⟨?_,fun i hi => bound.data i (Nat.le_trans (Nat.le_max_left _ _) hi),
        fun i hi => bound.epochs i (Nat.le_trans (Nat.le_max_left _ _) hi)⟩,?_⟩
    · intro i hi
      change max f.width (xs.length+1) ≤ i at hi
      simp only [sharedFrame,bindNames_outside _ _ _ _ (by omega : i ≤ 0 ∨ 0 + xs.length < i)]
      simp [put,Owner.empty,show i ≠ 0 by omega]
    · intro i x link
      obtain ⟨hx,same⟩ := bindNames_at (f := f) xs (put Owner.empty 0 (some 0)) 0 i link
      obtain ⟨_,s,src⟩ := active x hx
      exact ⟨s,src,same.trans src,by simp [sharedFrame],rfl,rfl⟩
  · change bindNames _ _ 0 _ 0 = _
    rw [bindNames_outside _ _ _ _ (by omega)]
    rfl

-- 将孙帧的读取沿两次调用映回原所有者。只要求所选链接能逐层追溯。
theorem SharedInputs.compose {caller child nested : Frame} {first next links : Ports}
    (outer : SharedInputs caller child first) (inner : SharedInputs child nested next)
    (source : ∀ i x, links.lookup i = some x →
      ∃ j, next.lookup i = some j ∧ first.lookup j = some x) :
    SharedInputs caller nested links := by
  refine ⟨inner.toWithin,?_⟩
  intro i x hit
  obtain ⟨j,toChild,toCaller⟩ := source i x hit
  obtain ⟨s,src,atChild,_,a,b⟩ := outer.binding j x toCaller
  obtain ⟨t,same,atNested,live,c,d⟩ := inner.binding i j toChild
  rw [atChild] at same
  cases same
  exact ⟨s,src,atNested,live,c.trans a,d.trans b⟩

theorem enter_shared (bound : Within f) (root : f.env 0 = some 0)
    (vx : x ∉ f.vacant) (vy : y ∉ f.vacant) (src : f.env x = some s) (dst : f.env y = some t) :
    enter f [(.shared,x),(.shared,y)] true = .ok (f,pairFrame f s t) ∧
      SharedInputs f (pairFrame f s t) [(1,x),(2,y)] := by
  have active : ∀ z ∈ [x,y], z ∉ f.vacant ∧ ∃ k, f.env z = some k := by
    intro z mem
    simp at mem
    rcases mem with rfl | rfl
    · exact ⟨vx,s,src⟩
    · exact ⟨vy,t,dst⟩
  obtain ⟨child,hit,links,_⟩ := enter_shared_many [x,y] bound root active
  have eq : enter f [(.shared,x),(.shared,y)] true = .ok (f,pairFrame f s t) :=
    enter_pair (a := .shared) (b := .shared) rfl rfl root vx vy src dst
      |>.trans (by simp [Passing.exclusive])
  cases eq.symm.trans hit
  exact ⟨eq,links⟩

variable {p : E.State} {child : Frame} {ports : Ports} {i : Nat}

private theorem check_read (h : Matches f p) (src : f.env x = some s) :
    p.advance [.read x] = some p := by
  have visible := h.namesAgree x
  simp [Projection.domain,src] at visible
  obtain ⟨slot,hit⟩ := Option.isSome_iff_exists.mp visible
  have live := (p.owns.cover slot).mpr ⟨x,hit⟩
  apply Owner.Frame.advance_iff.mpr
  simp [Owner.evalWith,Owner.lower,Owner.resolve,hit,execute,Table.step,Table.lookup,live,Table.applyAt]

-- 用上层所有者名验证读。两次读可以选择同一根，执行器仍按形参名读取。
theorem shared_read {n : Nat} (label : String) (h : Matches f p)
    (inputs : SharedInputs f child ports) (link : ports.lookup i = some x)
    (src : f.env x = some s) (val : f.heap.data s = some n) :
    Owner.SharedAlias.rewrite ports (.read i) = some (.read x) ∧
    p.advance [.read x] = some p ∧
    ∃ out, memory child (.read i) label = .ok out ∧ SharedInputs f out ports ∧
      out.stack = .scalar (decode n) :: child.stack ∧ out.env = child.env ∧
      out.heap = {child.heap with acc := n} ∧ out.exec.remaining = child.exec.remaining ∧
      out.pending = child.pending := by
  obtain ⟨k,origin,atChild,_,same,_⟩ := inputs.binding i x link
  rw [src] at origin
  cases origin
  obtain ⟨out,run,bound,env,heap,_,vac,pend,stk,quota,_⟩ :=
    read_slot label inputs.toWithin atChild (same.trans val)
  refine ⟨by simp [Owner.SharedAlias.rewrite,Owner.SharedAlias.root,link],
    check_read h src,out,run,⟨bound,?_⟩,stk,env,heap,quota,pend⟩
  intro j y hit
  rw [env,heap,vac]
  exact inputs.binding j y hit

/-- 任意形参的读取都可以直接回到调用者的 E 状态。沿用返回的 SharedInputs，
    可继续读取任意位置，无须把子帧当作唯一所有者表。 -/
theorem read_shared_at {xs : List Nat} {j : Nat} (label : String) (h : Matches f p)
    (inputs : SharedInputs f child (sharedPorts xs)) (arg : xs[j]? = some x) :
    Owner.SharedAlias.rewrite (sharedPorts xs) (.read (j+1)) = some (.read x) ∧
    p.advance [.read x] = some p ∧
    ∃ s n out, f.env x = some s ∧ f.heap.data s = some n ∧
      memory child (.read (j+1)) label = .ok out ∧ SharedInputs f out (sharedPorts xs) ∧
      out.stack = .scalar (decode n) :: child.stack ∧ out.env = child.env ∧
      out.heap = {child.heap with acc := n} ∧ out.exec.remaining = child.exec.remaining ∧
      out.pending = child.pending := by
  have link := (sharedPorts_lookup xs j).trans arg
  obtain ⟨s,src,_⟩ := inputs.binding _ _ link
  obtain ⟨n,val⟩ := Option.isSome_iff_exists.mp (h.valid _ _ src)
  obtain ⟨rewrite,checked,out,result⟩ := shared_read label h inputs link src val
  exact ⟨rewrite,checked,s,n,out,src,val,result⟩

theorem read_twice {n : Nat} (h : Matches f p) (root : f.env 0 = some 0)
    (vx : x ∉ f.vacant) (src : f.env x = some s) (val : f.heap.data s = some n) :
    ∃ start mid last, enter f [(.shared,x),(.shared,x)] true = .ok (f,start) ∧
      memory start (.read 1) "left" = .ok mid ∧ memory mid (.read 2) "right" = .ok last ∧
      last.stack = [.scalar (decode n),.scalar (decode n)] ∧
      last.heap = {f.heap with acc := n} ∧ SharedInputs f last [(1,x),(2,x)] ∧
      p.advance [.read x,.read x] = some p := by
  obtain ⟨hit,ports⟩ := enter_shared h.toWithin root vx vx src src
  obtain ⟨_,a,mid,first,more,one,_,heap,_,_⟩ :=
    shared_read (i := 1) "left" h ports rfl src val
  obtain ⟨_,b,last,second,done,two,_,heap',_,_⟩ :=
    shared_read (i := 2) "right" h more rfl src val
  exact ⟨_,mid,last,hit,first,second,by rw [two,one]; rfl,by rw [heap',heap]; rfl,
    done,Owner.Target.cat a b⟩

end Accord.Run
