import SHITalgebra.Derived.L1.L1RecChange

/-! 换参递归的有限投影。每个已特化的过程只有一个递归目标。
    沿目标找到环后，将完整绕行的下降和返回分别投影为循环。
    源路径取相同的绕行次数，E 还检查两侧次数不同的路径。 -/
namespace SHITalgebra.L1.UnifiedChange
open Owner Creation RecChange
open Unwind (Piece Context)
open E.Capability (Trace Key)
open Loop (Valid)

section
variable {n : Nat} {defs : Group n} {j root : Fin n} {fuel d : Nat}
  {host : List Key} {f g : E.State} {xs ys : List Instr}

def extend (a : Summary) (e : Link) (p : Piece) : Piece :=
  (Piece.block a.direct).branch ((Piece.block e.down).seq (p.seq (.block e.up)))

structure Span where
  exits : Piece
  down : List Instr
  up : List Instr

-- exits 覆盖回到 root 之前各层的直达分支。返回段按相反顺序拼接。
def span (defs : Group n) (root j : Fin n) : Nat → Option Span
  | 0 => none
  | k+1 => do
    let (a,e) ← build defs j
    if (defs j).target = root then
      return ⟨.block a.direct,e.down,e.up⟩
    let child ← span defs root (defs j).target k
    return ⟨extend a e child.exits,e.down ++ child.down,child.up ++ e.up⟩

def repeatBlock (ops : List Instr) : Piece := (Piece.block ops).repeatBody

def Span.close (s : Span) : Piece :=
  (repeatBlock s.down).seq (s.exits.seq (repeatBlock s.up))

-- 搜索上限来自定义数。任一入口都可以先走一段不在环上的路径。
def plan (defs : Group n) (j : Fin n) : Nat → Option Piece
  | 0 => none
  | k+1 => do
    match span defs j j n with
    | some s => return s.close
    | none =>
      let (a,e) ← build defs j
      return extend a e (← plan defs (defs j).target k)

structure At (defs : Group n) (j : Fin n) (f g : E.State) : Prop where
  witness : ∃ a, summarize (defs j) = some a ∧
    Context a.entry (defs j).names f ∧ Context a.out (defs j).exitNames g

private theorem edges {a : Summary} {e : Link}
    (atJ : At defs j f g) (hit : build defs j = some (a,e)) :
    f.advance a.direct = some g ∧
    ∃ u v, At defs (defs j).target u v ∧
      f.advance e.down = some u ∧ v.advance e.up = some g := by
  obtain ⟨_,src,entry,exit⟩ := atJ.witness
  obtain ⟨eq,b,dst,linkOK⟩ := built hit
  rw [src] at eq
  cases eq
  obtain ⟨down,up,_⟩ := linked src dst linkOK
  obtain ⟨u,v,left,right,_⟩ := contexts dst
  exact ⟨advance entry exit (summary src).2,u,v,⟨_,dst,left,right⟩,
    advance entry left down,advance right exit up⟩

private theorem unique {u v : E.State} (left : At defs j f g) (right : At defs j u v) :
    f = u ∧ g = v := by
  obtain ⟨_,a,l,r⟩ := left.witness
  obtain ⟨_,b,m,t⟩ := right.witness
  rw [a] at b
  cases b
  exact ⟨Frame.same_frame (l.env.trans m.env.symm) (by simp),
         Frame.same_frame (r.env.trans t.env.symm) (by simp)⟩

private theorem extend_ok {a : Summary} {e : Link} {p : Piece} {u v : E.State}
    (base : f.advance a.direct = some g) (down : f.advance e.down = some u)
    (up : v.advance e.up = some g) (inner : Valid host u v p) :
    Valid host f g (extend a e p) :=
  (Unwind.block_checked base).branch
    ((Unwind.block_checked down).seq (inner.seq (Unwind.block_checked up)))

variable {s : Span} {p : Piece}

private theorem span_ok {u v : E.State} (start : At defs j f g) (goal : At defs root u v)
    (hit : span defs root j fuel = some s) :
    Valid host f g s.exits ∧ f.advance s.down = some u ∧ v.advance s.up = some g := by
  induction fuel generalizing j f g s with
  | zero => contradiction
  | succ k ih =>
    rw [span] at hit
    obtain ⟨⟨_,_⟩,found,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨base,_,_,child,down,up⟩ := edges start found
    dsimp only at rest
    split at rest
    · rename_i reached
      rw [reached] at child
      obtain ⟨rfl,rfl⟩ := unique child goal
      cases rest
      exact ⟨Unwind.block_checked base,down,up⟩
    · obtain ⟨_,next,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨inside,a,b⟩ := ih child next
      exact ⟨extend_ok base down up inside,Target.cat down a,Target.cat b up⟩

private theorem repeat_ok (pass : f.advance xs = some f) :
    Valid host f f (repeatBlock xs) :=
  ⟨by simp [repeatBlock,Piece.repeatBody,Piece.block,E.Capability.Code.resources,E.build,pass,E.same],
   by simp [repeatBlock,Piece.repeatBody,Piece.block,E.Capability.Code.needs]⟩

theorem plan_ok (start : At defs j f g) (hit : plan defs j fuel = some p) :
    Valid host f g p := by
  induction fuel generalizing j f g p with
  | zero => contradiction
  | succ k ih =>
    rw [plan] at hit
    split at hit
    · rename_i cycle
      cases hit
      obtain ⟨exits,down,up⟩ := span_ok (host := host) start start cycle
      exact (repeat_ok down).seq (exits.seq (repeat_ok up))
    · obtain ⟨⟨_,_⟩,found,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,next,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨base,_,_,child,down,up⟩ := edges start found
      exact extend_ok base down up (ih child next)

abbrev Seen (p : Piece) (ops : List Instr) := Trace p.code p.plan ops [] true

private theorem wrap {a : Summary} {e : Link} (inner : Seen p xs) :
    Seen (extend a e p) (e.down ++ xs ++ e.up) := by
  rw [List.append_assoc]
  exact .right (Trace.next (ks := []) (.resource .done)
    (Trace.next (ks := []) inner (.resource .done)))

-- 对固定的有限执行，要么在本圈内退出，要么绕完一圈，剩余的递归深度严格减少。
private theorem split_span (hit : span defs root j fuel = some s)
    (ran : trace defs j d = some xs) :
    Seen s.exits xs ∨ ∃ m < d, ∃ ys, trace defs root m = some ys ∧
      xs = s.down ++ ys ++ s.up := by
  induction fuel generalizing j d xs s with
  | zero => contradiction
  | succ k ih =>
    rw [span] at hit
    obtain ⟨⟨a,e⟩,found,rest⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at rest
    cases d with
    | zero =>
      simp [trace,found] at ran
      subst xs
      split at rest
      · cases rest
        exact .inl (.resource .done)
      · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
        cases eq
        exact .inl (.left (.resource .done))
    | succ d =>
      simp only [trace,found,Option.bind_eq_bind,Option.bind_some] at ran
      obtain ⟨ys,inner,eq⟩ := Option.bind_eq_some_iff.mp ran
      cases eq
      split at rest
      · rename_i reached
        cases rest
        rw [reached] at inner
        exact .inr ⟨d,by omega,ys,inner,rfl⟩
      · obtain ⟨_,next,eq⟩ := Option.bind_eq_some_iff.mp rest
        cases eq
        rcases ih next inner with direct | ⟨m,lt,ops,last,same⟩
        · exact .inl (wrap direct)
        · exact .inr ⟨m,by omega,ops,last,by simp [same,List.append_assoc]⟩

-- 用相同的次数构造两侧循环的见证。返回侧在已有轨迹的末尾追加一圈。
private def copies (ops : List Instr) : Nat → List Instr
  | 0 => []
  | k+1 => ops ++ copies ops k

private theorem snoc (ops : List Instr) (k : Nat) :
    copies ops (k+1) = copies ops k ++ ops := by
  induction k with
  | zero => simp [copies]
  | succ k ih => exact (congrArg (ops ++ ·) ih).trans (List.append_assoc _ _ _).symm

private theorem repeated (ops : List Instr) (k : Nat) :
    Seen (repeatBlock ops) (copies ops k) := by
  induction k with
  | zero => exact .stop
  | succ k ih => exact Trace.again (ks := []) (.resource .done) ih

private theorem cycles (hit : span defs j j fuel = some s)
    (ran : trace defs j d = some xs) :
    ∃ k mid, Seen s.exits mid ∧ xs = copies s.down k ++ mid ++ copies s.up k := by
  induction d using Nat.strongRecOn generalizing xs with
  | ind d ih =>
    rcases split_span hit ran with direct | ⟨m,lt,ops,last,same⟩
    · exact ⟨0,xs,direct,by simp [copies]⟩
    obtain ⟨k,mid,seen,eq⟩ := ih m lt last
    refine ⟨k+1,mid,seen,?_⟩
    rw [same,eq,copies,snoc s.up]
    simp only [List.append_assoc]

theorem covered (hit : plan defs j fuel = some p) (ran : trace defs j d = some xs) :
    Seen p xs := by
  induction fuel generalizing j d xs p with
  | zero => contradiction
  | succ k ih =>
    rw [plan] at hit
    split at hit
    · rename_i cycle
      cases hit
      obtain ⟨count,mid,seen,rfl⟩ := cycles cycle ran
      rw [List.append_assoc]
      exact Trace.next (ks := []) (repeated _ count) (Trace.next (ks := []) seen (repeated _ count))
    · obtain ⟨⟨_,_⟩,found,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,next,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      cases d with
      | zero =>
        simp [trace,found] at ran
        subst xs
        exact .left (.resource .done)
      | succ d =>
        simp only [trace,found,Option.bind_eq_bind,Option.bind_some] at ran
        obtain ⟨_,inner,eq⟩ := Option.bind_eq_some_iff.mp ran
        cases eq
        exact wrap (ih next inner)

-- 若计划生成失败，沿目标走 fuel 步将经过 fuel+1 个不同的编号。
private def path (defs : Group n) (j : Fin n) : Nat → List (Fin n)
  | 0 => []
  | k+1 => j :: path defs (defs j).target k

private theorem missed (ok : checkGroup defs = true) (miss : span defs root j fuel = none)
    (le : d ≤ fuel) : root ∉ path defs (defs j).target d := by
  induction fuel generalizing j d with
  | zero => have : d = 0 := by omega
            simp [this,path]
  | succ k ih =>
    obtain ⟨_,_,hit⟩ := available ok j
    by_cases eq : (defs j).target = root
    · simp [span,hit,eq] at miss
    have next : span defs root (defs j).target k = none := by
      cases h : span defs root (defs j).target k with
      | none => rfl
      | some => simp [span,hit,eq,h] at miss
    cases d with
    | zero => simp [path]
    | succ m =>
      rw [path,List.mem_cons]
      exact fun bad => bad.elim (Ne.symm eq) (ih next (by omega))

private theorem distinct (ok : checkGroup defs = true) (le : fuel ≤ n)
    (fail : plan defs j fuel = none) : (path defs j (fuel+1)).Nodup := by
  induction fuel generalizing j with
  | zero => simp [path]
  | succ k ih =>
    obtain ⟨_,_,hit⟩ := available ok j
    cases cycle : span defs j j n with
    | some => simp [plan,cycle] at fail
    | none =>
      cases tail : plan defs (defs j).target k with
      | some => simp [plan,cycle,hit,tail] at fail
      | none =>
        rw [path,List.nodup_cons]
        exact ⟨missed ok cycle le,ih (by omega) tail⟩

theorem planned (ok : checkGroup defs = true) (j : Fin n) :
    ∃ p, plan defs j n = some p := by
  cases h : plan defs j n with
  | some p => exact ⟨p,rfl⟩
  | none =>
    have len (i : Fin n) (k : Nat) : (path defs i k).length = k := by
      induction k generalizing i <;> simp_all only [path,List.length_nil,List.length_cons]
    have bound := (distinct ok (Nat.le_refl n) h).length_le_of_subset
      (l₂ := List.finRange n) (by simp [List.subset_def])
    simp [len] at bound
    omega

-- 可见动作从源调用构造，独立于计划。实际 F 由各段的 Direct.lower 决定。
def source (defs : Group n) (j : Fin n) : Nat → List Instr
  | 0 => (defs j).base.source
  | k+1 => (defs j).down.source ++ source defs (defs j).target k ++ (defs j).up.source

theorem source_eq (ok : checkGroup defs = true) (ran : trace defs j d = some xs) :
    Resume.source xs = source defs j d := by
  induction d generalizing j xs with
  | zero =>
    obtain ⟨_,_,hit⟩ := available ok j
    simp [trace,hit] at ran
    subst xs
    exact Direct.source (summary (built hit).1).2
  | succ d ih =>
    obtain ⟨_,_,hit⟩ := available ok j
    obtain ⟨src,_,dst,linkOK⟩ := built hit
    obtain ⟨down,up,_⟩ := linked src dst linkOK
    simp only [trace,hit,Option.bind_eq_bind,Option.bind_some] at ran
    obtain ⟨_,inner,eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    rw [Resume.source_append,Resume.source_append,Direct.source down,ih inner,Direct.source up]
    rfl

end

structure Site where
  count : Nat
  defs : Group count
  target : Fin count

def Site.root (u : Site) := u.defs u.target

def Site.names (u : Site) (ns : List Name) :=
  ns ++ Aggregate.leaves u.root.base.into

-- setup 是入口形状的样本。只比对当前状态，不重放样本的创建操作。
def lower (st : State) (ns : List Name) (u : Site) : Option (State × Piece) := do
  let a ← summarize u.root
  if checkGroup u.defs && same st ns a.entry u.root.names then
    return (a.out,← plan u.defs u.target u.count)
  else none

variable {st out : State} {ns : List Name} {u : Site} {host : List Key} {f : E.State} {p : Piece}

theorem linked_at (ctx : Context st ns f) (pass : lower st ns u = some (out,p)) :
    checkGroup u.defs = true ∧ plan u.defs u.target u.count = some p ∧
    ∃ a g, summarize u.root = some a ∧ st = a.entry ∧ out = a.out ∧
      At u.defs u.target f g ∧ Context out (u.names ns) g := by
  obtain ⟨a,src,rest⟩ := Option.bind_eq_some_iff.mp pass
  split at rest
  case isFalse => contradiction
  rename_i gate
  obtain ⟨ok,agree⟩ := Bool.and_eq_true_iff.mp gate
  obtain ⟨_,generated,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨_,g,entry,exit,_⟩ := contexts src
  obtain ⟨rfl,rfl⟩ := identical ctx entry agree
  obtain ⟨_,after,_⟩ := Direct.advance ctx (summary src).2
  have eq := Frame.same_frame (after.env.trans exit.env.symm) (by simp)
  exact ⟨ok,generated,a,g,src,rfl,rfl,⟨a,src,entry,exit⟩,eq ▸ after⟩

theorem checked (ctx : Context st ns f) (pass : lower st ns u = some (out,p)) :
    ∃ g, Context out (u.names ns) g ∧ Valid host f g p := by
  obtain ⟨_,built,_,_,_,_,_,atJ,after⟩ := linked_at ctx pass
  exact ⟨_,after,plan_ok atJ built⟩

theorem selected (ctx : Context st ns f) (pass : lower st ns u = some (out,p)) (depth : Nat) :
    ∃ g ops, Context out (u.names ns) g ∧
      Resume.source ops = source u.defs u.target depth ∧
      f.advance ops = some g ∧ Seen p ops ∧ Protects st u.root.base ops := by
  obtain ⟨ok,built,a,g,src,eq,_,atJ,after⟩ := linked_at ctx pass
  obtain ⟨b,dst,entry,exit⟩ := atJ.witness
  rw [show summarize (u.defs u.target) = some a from src] at dst
  cases dst
  obtain ⟨ops,ran,step,protectedOps⟩ := projected ok src entry exit depth
  rw [eq]
  exact ⟨g,ops,after,source_eq ok ran,step,covered built ran,protectedOps⟩

theorem paused {h : Heap} (ctx : Context st ns f) (pass : lower st ns u = some (out,p))
    (wf : NoFuture h) (proj : project h = st.table) (depth : Nat) :
    ∃ front rest env k, descend u.defs u.target depth = some front ∧ Seen p (front ++ rest) ∧
      evalWith Heap.step st.env h front = some (env,k) ∧ OwnOK env (project k) ∧ NoFuture k ∧
      ∀ x slot, Direct.keep st u.root.base x = some slot →
        env x = some slot ∧ k.epoch slot = h.epoch slot ∧ k.data slot = h.data slot := by
  obtain ⟨ok,built,_,_,src,eq,_⟩ := linked_at ctx pass
  subst st
  obtain ⟨front,rest,down,full⟩ := descent ok u.target depth
  obtain ⟨_,_,_,hit,safe⟩ := RecChange.paused ok src wf proj depth
  rw [down] at hit
  cases hit
  exact ⟨_,_,_,_,down,covered built full,safe⟩

end SHITalgebra.L1.UnifiedChange
