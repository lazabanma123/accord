import Accord.Interpreter.Memory
import SHITalgebra.Derived.Borrow.SharedAlias

/-! 两个活跃堆参数的调用入口，以及把共享形参的读取映回暂停帧。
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

theorem enter_shared (bound : Within f) (root : f.env 0 = some 0)
    (vx : x ∉ f.vacant) (vy : y ∉ f.vacant) (src : f.env x = some s) (dst : f.env y = some t) :
    enter f [(.shared,x),(.shared,y)] true = .ok (f,pairFrame f s t) ∧
      SharedInputs f (pairFrame f s t) [(1,x),(2,y)] := by
  constructor
  · exact enter_pair (a := .shared) (b := .shared) rfl rfl root vx vy src dst
      |>.trans (by simp [Passing.exclusive])
  refine ⟨⟨?_,fun i hi => bound.data i (Nat.le_trans (Nat.le_max_left _ _) hi),
    fun i hi => bound.epochs i (Nat.le_trans (Nat.le_max_left _ _) hi)⟩,?_⟩
  · intro i hi
    change max f.width 3 ≤ i at hi
    simp [pairFrame,put,Owner.empty,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
  · intro i z link
    by_cases a : i = 1
    · subst i
      change some x = some z at link
      cases link
      exact ⟨s,src,rfl,by simp [pairFrame],rfl,rfl⟩
    by_cases b : i = 2
    · subst i
      change some y = some z at link
      cases link
      exact ⟨t,dst,rfl,by simp [pairFrame],rfl,rfl⟩
    simp [List.lookup,show (i == 1) = false by simpa using a,show (i == 2) = false by simpa using b] at link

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
