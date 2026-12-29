import SHITalgebra.Derived.L1.L1RecGrow

/-! 递归交接后的调用者作用域。容器内的位置可以复用，弹出的节点仍归调用者。
    静态检查两个 pop 出口，具体回放才按深度选择分支。 -/
namespace SHITalgebra.L1.RecUse
open Owner Creation
open Owner.Dynamic (Stack Member Covers)
open RecGrow (Layout Ready Program)
open Unwind (Context Handler)
open E.Capability (Key)
open Dispatch (Cases Tag)

inductive Body where
  | done
  | push (value : Nat) (rest : Body)
  | pop (dst : Name) (found empty : Body)
  | read (x : Name) (rest : Body)
  | putBack (x : Name) (rest : Body)

-- box 已移出，原名留给新分配的临时值。弹出的名字不能占用外层绑定。
def vacant (l : Layout) (st : State) (x : Name) :=
  x < l.base ∧ x ≠ l.box ∧ x ≠ l.ret ∧ st.env x = none

instance (l : Layout) (st : State) (x : Name) : Decidable (vacant l st x) := by
  unfold vacant
  infer_instance

def dropName (xs : List Name) (x : Name) := xs.filter (· != x)

def valid (l : Layout) (st : State) (held : List Name) : Body → Bool
  | .done => true
  | .push _ k => valid l st held k
  | .read x k => held.contains x && valid l st held k
  | .putBack x k => held.contains x && valid l st (dropName held x) k
  | .pop x yes no => decide (vacant l st x ∧ x ∉ held) &&
      valid l st (x :: held) yes && valid l st held no

structure Cursor where
  depth : Nat
  fresh : Slot
  held : List Name := []

def Cursor.start (l : Layout) (n : Nat) : Cursor := ⟨n,l.base+n,[]⟩
def Cursor.more (c : Cursor) : Cursor := ⟨c.depth+1,c.fresh+1,c.held⟩
def Cursor.take (c : Cursor) (x : Name) : Cursor := ⟨c.depth-1,c.fresh,x :: c.held⟩
def Cursor.back (c : Cursor) (x : Name) : Cursor := ⟨c.depth+1,c.fresh,dropName c.held x⟩

structure Path where
  last : Cursor
  body : List Event

def Path.prepend (es : List Event) (path : Path) : Path :=
  {path with body := es ++ path.body}

def lower (l : Layout) (c : Cursor) : Body → Path
  | .done => ⟨c,[.write l.ret c.depth]⟩
  | .push val k => Path.prepend [.alloc l.box c.fresh val .value l.ret,
      .move l.box (l.base+c.depth)] (lower l c.more k)
  | .pop x yes no =>
    if c.depth = 0 then lower l c no
    else Path.prepend [.move (l.base+(c.depth-1)) x] (lower l (c.take x) yes)
  | .read x k => Path.prepend [.read x] (lower l c k)
  | .putBack x k => Path.prepend [.move x (l.base+c.depth)] (lower l (c.back x) k)

structure Inv (l : Layout) (st : State) (p : Slot) (w : Stack) (c : Cursor) : Prop where
  ok : Dynamic.OK l.base w
  depth : w.depth = c.depth
  cover : Covers l.base w [p]
  root : w.state.env l.ret = some p
  spare : ∀ s, c.fresh ≤ s → w.state.table.live s = false
  bound : l.base ≤ c.fresh
  outside : ∀ x, x < l.base → x ∉ c.held → w.state.env x = transfer st.env l.box l.ret x
  taken : ∀ x ∈ c.held, vacant l st x ∧
    ∃ s, w.state.env x = some s ∧ (s,p) ∈ w.state.history.links ∧
      s ∉ w.state.history.allocators
  erase : w.state.history.retain st.table = st.history

variable {l : Layout} {st : State} {ns : List Name} {f : E.State} {w : Stack}
  {p : Slot} {c : Cursor} {x : Name} {body : Body}

theorem start (ctx : Context st ns f) (r : Ready l st ns) (vs : List Nat) :
    ∃ w p, scan st (RecGrow.pre l vs) = some w.state ∧ st.env l.box = some p ∧
      Inv l st p w (.start l vs.length) := by
  obtain ⟨w,p,ran,d,ok,cover,src,_,root,inside,outer,hist⟩ := RecGrow.delivered ctx r vs
  refine ⟨w,p,ran,src,ok,d,cover,root,?_,Nat.le_add_right _ _,
    fun x lo _ => outer x lo,by simp [Cursor.start],hist⟩
  intro s high
  change l.base + vs.length ≤ s at high
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨y,hit⟩ := (ok.core.owns.cover s).mp live
  by_cases small : y < l.base
  · rw [outer y small] at hit
    have old := (ctx.good.owns.cover s).mpr ⟨swap l.box l.ret y,hit⟩
    have lt := r.2.2.2.2.2.2.1 _ ((ctx.good.recorded.cover s).mpr old)
    exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) high)) lt
  · have present := (ok.dense y (Nat.le_of_not_lt small)).mp
      (Option.isSome_iff_exists.mpr ⟨_,hit⟩)
    rw [d] at present
    have cell := inside (y-l.base) (by
      exact Nat.lt_of_add_lt_add_left
        (show l.base + (y-l.base) < l.base + vs.length by
          rwa [Nat.add_sub_of_le (Nat.le_of_not_lt small)]))
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt small),hit] at cell
    cases cell
    exact Nat.not_lt_of_ge high present

theorem Inv.held (inv : Inv l st p w c) (mem : x ∈ c.held) :
    ∃ s, w.state.env x = some s ∧ ¬ Member l.base w s ∧
      Bundle.release w.state.history.links w.state.table (.use (.slot p) .free) = none := by
  obtain ⟨fresh,s,src,edge,_⟩ := inv.taken x mem
  exact ⟨s,src,Dynamic.disjoint inv.ok fresh.1 src,Dynamic.blocked inv.ok edge⟩

theorem take (r : Ready l st ns) (inv : Inv l st p w c)
    (fresh : vacant l st x) (free : x ∉ c.held) (ne : c.depth ≠ 0) :
    ∃ u s, Dynamic.pop l.base w x = some (u,some s) ∧
      step w.state (.move (l.base+(c.depth-1)) x) = some u.state ∧
      Inv l st p u (c.take x) := by
  have none : w.state.env x = none := by
    rw [inv.outside x fresh.1 free]
    simp [transfer,swap,fresh.2.1,fresh.2.2.1,fresh.2.2.2]
  let top := l.base + (c.depth-1)
  have live := (inv.ok.dense top (Nat.le_add_right _ _)).mpr (by
    rw [inv.depth]; exact Nat.add_lt_add_left (by omega) _)
  obtain ⟨s,src⟩ := Option.isSome_iff_exists.mp live
  let u : Stack := ⟨{w.state with env := transfer w.state.env top x},c.depth-1⟩
  have moved : step w.state (.move top x) = some u.state := by
    simp [step,History.record,Event.instr,move_unchanged Table.step w.state.table src none,u]
  have pass : Dynamic.pop l.base w x = some (u,some s) := by
    have d : w.depth = (c.depth-1)+1 := by rw [inv.depth]; omega
    simp [Dynamic.pop,d,guard,fresh.1,show l.base + (c.depth-1) = top from rfl,src,moved,u]
  obtain ⟨ok,_,_,_,dst,_,same,members⟩ := Dynamic.popped inv.ok pass
  obtain ⟨cov,q,hq,link,_⟩ := Dynamic.pop_summary inv.ok inv.cover pass
  obtain rfl := List.mem_singleton.mp hq
  refine ⟨u,s,pass,moved,ok,rfl,cov,(same _ r.2.2.1 fresh.2.2.1.symm).trans inv.root,
    inv.spare,inv.bound,?_,?_,inv.erase⟩
  · intro z lo outside
    simp only [Cursor.take,List.mem_cons,not_or] at outside
    exact (same z lo outside.1).trans (inv.outside z lo outside.2)
  · intro z mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨fresh,s,dst,link,inv.ok.leaf s ((members s).mpr (.inl rfl))⟩
    obtain ⟨pub,t,bound,edge⟩ := inv.taken z old
    exact ⟨pub,t,(same z pub.1 (by rintro rfl; contradiction)).trans bound,edge⟩

private theorem vacantTop (inv : Inv l st p w c) :
    w.state.env (l.base+c.depth) = none := by
  simpa [inv.depth] using inv.ok.dense (l.base+c.depth) (Nat.le_add_right _ _)

theorem back (r : Ready l st ns) (inv : Inv l st p w c) (mem : x ∈ c.held) :
    ∃ u, Dynamic.push l.base w x = some u ∧
      step w.state (.move x (l.base+c.depth)) = some u.state ∧
      Inv l st p u (c.back x) := by
  obtain ⟨fresh,s,src,edge,leaf⟩ := inv.taken x mem
  let top := l.base+c.depth
  let u : Stack := ⟨{w.state with env := transfer w.state.env x top},c.depth+1⟩
  have moved : step w.state (.move x top) = some u.state := by
    simp [step,History.record,Event.instr,move_unchanged Table.step w.state.table src
      (vacantTop inv),u,top]
  have pass : Dynamic.push l.base w x = some u := by
    simp [Dynamic.push,guard,fresh.1,src,leaf,inv.depth,show l.base+c.depth = top from rfl,moved,u]
  obtain ⟨ok,_,_,_,gone,same,_⟩ := Dynamic.pushed inv.ok pass
  have cov := Dynamic.push_summary inv.ok inv.cover pass src edge (List.mem_singleton_self _)
  refine ⟨u,pass,moved,ok,rfl,cov,(same _ r.2.2.1 fresh.2.2.1.symm).trans inv.root,
    inv.spare,inv.bound,?_,?_,inv.erase⟩
  · intro z lo outside
    by_cases eq : z = x
    · subst z
      simp [gone,transfer,swap,fresh.2.1,fresh.2.2.1,fresh.2.2.2]
    have prior : z ∉ c.held := by simpa [Cursor.back,dropName,eq] using outside
    exact (same z lo eq).trans (inv.outside z lo prior)
  · intro z hit
    simp [Cursor.back,dropName] at hit
    obtain ⟨pub,t,bound,link⟩ := inv.taken z hit.1
    exact ⟨pub,t,(same z pub.1 hit.2).trans bound,link⟩

theorem push (ctx : Context st ns f) (r : Ready l st ns) (src : st.env l.box = some p)
    (inv : Inv l st p w c) (val : Nat) :
    ∃ u, Dynamic.grow l.base w l.box ⟨c.fresh,val,l.ret⟩ = some u ∧
      scan w.state [.alloc l.box c.fresh val .value l.ret,.move l.box (l.base+c.depth)] =
        some u.state ∧ Inv l st p u c.more := by
  have box := r.1
  have ret := r.2.2.1
  have outside : l.box ∉ c.held := fun h => (inv.taken _ h).1.2.1 rfl
  have freeName : w.state.env l.box = none := by
    rw [inv.outside _ box outside]
    simp [transfer,swap,r.2.2.2.2.1]
  have parent : p ∈ w.state.history.allocators := by
    obtain ⟨q,member,hit⟩ := r.2.2.2.2.2.2.2
    rw [src] at hit
    cases hit
    rw [← inv.erase,History.retain] at member
    exact (List.mem_filter.mp member).1
  have unused := inv.spare c.fresh (Nat.le_refl _)
  have leaf : c.fresh ∉ w.state.history.allocators := by
    intro hit
    exact Bool.noConfusion (unused.symm.trans (inv.ok.core.recorded.current _ hit))
  have dead : st.table.live c.fresh = false := Bool.eq_false_iff.mpr fun live =>
    Nat.not_lt_of_ge inv.bound (r.2.2.2.2.2.2.1 _ ((ctx.good.recorded.cover _).mpr live))
  let top := l.base+c.depth
  have ne : top ≠ l.box := Nat.ne_of_gt (Nat.lt_of_lt_of_le box (Nat.le_add_right _ _))
  let mid : State := ⟨put w.state.env l.box (some c.fresh),
    {w.state.table with live := put w.state.table.live c.fresh true},
    w.state.history.add c.fresh .value (some p)⟩
  have made : step w.state (.alloc l.box c.fresh val .value l.ret) = some mid := by
    simp [step,History.record,inv.root,parent,Event.instr,evalWith,Owner.lower,resolve,
      freeName,execute,Table.step,unused,mid]
  let u : Stack := ⟨{mid with env := transfer mid.env l.box top},c.depth+1⟩
  have fromTmp : mid.env l.box = some c.fresh := by simp [mid,put]
  have toCell : mid.env top = none := by
    have gone : w.state.env top = none := vacantTop inv
    simp [mid,put,ne,gone]
  have moved : step mid (.move l.box top) = some u.state := by
    simp [step,History.record,Event.instr,move_unchanged Table.step mid.table fromTmp toCell,u]
  have alloc : mid.history.allocators = w.state.history.allocators := rfl
  have pass : Dynamic.grow l.base w l.box ⟨c.fresh,val,l.ret⟩ = some u := by
    simp [Dynamic.grow,guard,box,ret,made,Dynamic.push,fromTmp,alloc,leaf,inv.depth,
      show l.base+c.depth = top from rfl,moved,u]
  obtain ⟨ok,_,same,_,_⟩ := Dynamic.grown inv.ok pass
  have cov := Dynamic.summary (rs := [⟨c.fresh,val,l.ret⟩]) (x := l.box) inv.ok inv.cover
    (u := u) (by simp [Dynamic.growAll,pass]) (by simp [Dynamic.permitted,ret,inv.root])
  refine ⟨u,pass,by simp [scan,show l.base+c.depth = top from rfl,made,moved],ok,rfl,cov,
    (same _ ret).trans inv.root,?_,Nat.le.step inv.bound,
    fun z lo no => (same z lo).trans (inv.outside z lo no),?_,?_⟩
  · intro s bound
    change c.fresh+1 ≤ s at bound
    have ne : s ≠ c.fresh := Nat.ne_of_gt bound
    simp [u,mid,put,ne,inv.spare s (Nat.le_of_succ_le bound)]
  · intro z hit
    obtain ⟨pub,t,bound,link,notAlloc⟩ := inv.taken z hit
    exact ⟨pub,t,(same z pub.1).trans bound,List.mem_cons_of_mem _ link,notAlloc⟩
  · exact Eq.trans (b := w.state.history.retain st.table)
      (by simp [u,mid,History.retain,History.add,dead]) inv.erase

theorem lowered (ctx : Context st ns f) (r : Ready l st ns) (src : st.env l.box = some p)
    (inv : Inv l st p w c) (pass : valid l st c.held body = true) :
    ∃ u, scan w.state (lower l c body).body = some u.state ∧
      Inv l st p u (lower l c body).last := by
  induction body generalizing c w with
  | done =>
    have live := (inv.ok.core.owns.cover p).mpr ⟨l.ret,inv.root⟩
    refine ⟨w,?_,inv⟩
    simp [lower,scan,step,History.record,Event.instr,evalWith,Owner.lower,resolve,
      inv.root,execute,Table.step,Table.lookup,live,Table.applyAt]
  | push val rest ih =>
    obtain ⟨_,_,one,next⟩ := push ctx r src inv val
    obtain ⟨u,tail,good⟩ := ih next pass
    exact ⟨u,RecGrow.scan_append one tail,good⟩
  | pop y yes no left right =>
    simp [valid] at pass
    by_cases empty : c.depth = 0
    · rw [lower,ite_eq_left empty]
      exact right inv pass.2
    obtain ⟨_,_,_,one,next⟩ := take r inv pass.1.1.1 pass.1.1.2 empty
    obtain ⟨u,tail,good⟩ := left next pass.1.2
    rw [lower,ite_eq_right empty]
    exact ⟨u,by simp [Path.prepend,scan,one,tail],good⟩
  | read y rest ih =>
    simp [valid] at pass
    obtain ⟨s,bound,_⟩ := inv.held pass.1
    have live := (inv.ok.core.owns.cover s).mpr ⟨y,bound⟩
    have one : step w.state (.read y) = some w.state := by
      simp [step,History.record,Event.instr,evalWith,Owner.lower,resolve,bound,execute,
        Table.step,Table.lookup,live,Table.applyAt]
    obtain ⟨u,tail,good⟩ := ih inv pass.2
    exact ⟨u,by simp [lower,Path.prepend,scan,one,tail],good⟩
  | putBack y rest ih =>
    simp [valid] at pass
    obtain ⟨_,_,one,next⟩ := back r inv pass.1
    obtain ⟨u,tail,good⟩ := ih next pass.2
    exact ⟨u,by simp [lower,Path.prepend,scan,one,tail],good⟩

def locals (l : Layout) (c : Cursor) := c.held ++ Dynamic.names l.base c.depth

theorem distinct (pass : valid l st c.held body = true) (once : c.held.Nodup) :
    (lower l c body).last.held.Nodup := by
  induction body generalizing c with
  | done => exact once
  | push _ _ ih => exact ih (c := c.more) pass once
  | read _ _ ih => exact ih (Bool.and_eq_true_iff.mp pass).2 once
  | putBack x _ ih =>
    exact ih (c := c.back x) (Bool.and_eq_true_iff.mp pass).2 (once.filter _)
  | pop x _ _ left right =>
    simp [valid] at pass
    rw [lower]
    split
    · exact right pass.2 once
    · exact left (c := c.take x) pass.1.2 (List.nodup_cons.mpr ⟨pass.1.1.2,once⟩)

theorem local_names (inv : Inv l st p w c) (once : c.held.Nodup) :
    (locals l c).Nodup ∧ (∀ z ∈ locals l c, w.state.env z ≠ none) ∧
    (∀ z ∈ locals l c, ∃ s, w.state.env z = some s ∧ (s,p) ∈ w.state.history.links) := by
  have high : ∀ z ∈ Dynamic.names l.base c.depth, l.base ≤ z := by
    intro z hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    exact Nat.le_add_right _ _
  have bound : ∀ z ∈ locals l c, ∃ s, w.state.env z = some s ∧
      (s,p) ∈ w.state.history.links := by
    intro z mem
    rcases List.mem_append.mp mem with held | node
    · obtain ⟨_,s,src,edge,_⟩ := inv.taken z held
      exact ⟨s,src,edge⟩
    have ge := high z node
    obtain ⟨i,lt,rfl⟩ := List.mem_map.mp node
    have live := (inv.ok.dense _ ge).mpr
      (by rw [inv.depth]; exact Nat.add_lt_add_left (List.mem_range.mp lt) _)
    obtain ⟨s,src⟩ := Option.isSome_iff_exists.mp live
    obtain ⟨q,mem,edge⟩ := inv.cover s ⟨_,ge,src⟩
    cases List.mem_singleton.mp mem
    exact ⟨s,src,edge⟩
  refine ⟨List.nodup_append.mpr ⟨once,?_,?_⟩,?_,bound⟩
  · rw [Dynamic.names,List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp
      (fun ne eq => ne (Nat.add_left_cancel eq))
  · intro z held y mem eq
    subst y
    exact Nat.not_lt_of_ge (high z mem) (inv.taken z held).1.1
  · intro z mem
    obtain ⟨_,src,_⟩ := bound z mem
    simp [src]

-- 两份清单都只含同一根下的叶节点。移回的名字不再出现在调用者的清单中。
theorem restored {env : Env} {h k : Heap}
    (ctx : Context st ns f) (r : Ready l st ns) (inv : Inv l st p w c)
    (exit : Exit (locals l c) w.state.env h env k) :
    env = transfer st.env l.box l.ret := by
  funext x
  rw [exit.names]
  by_cases small : x < l.base
  · have outside : x ∉ Dynamic.names l.base c.depth := by
      intro mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      exact Nat.not_lt_of_ge (Nat.le_add_right _ _) small
    by_cases held : x ∈ c.held
    · have free := (inv.taken x held).1
      simp [locals,held,transfer,swap,free.2.1,free.2.2.1,free.2.2.2]
    · simp [locals,held,outside,inv.outside x small held]
  · have high := Nat.le_of_not_lt small
    have unbound : st.env x = none := by
      cases hit : st.env x with
      | none => rfl
      | some s => exact (small (r.2.2.2.2.2.1 x (ctx.live x s hit))).elim
    have a := Nat.ne_of_gt (Nat.lt_of_lt_of_le r.1 high)
    have b := Nat.ne_of_gt (Nat.lt_of_lt_of_le r.2.2.1 high)
    simp only [transfer,swap,a,b,↓reduceIte,unbound]
    split
    · rfl
    rename_i outside
    cases hit : w.state.env x with
    | none => rfl
    | some s =>
      have bound := (inv.ok.dense x high).mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)
      rw [inv.depth] at bound
      have lt : x-l.base < c.depth := Nat.lt_of_add_lt_add_left
        (show l.base + (x-l.base) < l.base + c.depth by rwa [Nat.add_sub_of_le high])
      exact (outside (List.mem_append_right _ (List.mem_map.mpr
        ⟨x-l.base,List.mem_range.mpr lt,Nat.add_sub_of_le high⟩))).elim

def path (l : Layout) (vs : List Nat) (b : Body) := lower l (.start l vs.length) b
def events (l : Layout) (vs : List Nat) (b : Body) :=
  RecGrow.pre l vs ++ (path l vs b).body
def code (l : Layout) (vs : List Nat) (b : Body) :=
  (events l vs b).map Event.instr ++ (locals l (path l vs b).last).map Instr.free

theorem reached (ctx : Context st ns f) (r : Ready l st ns)
    (pass : valid l st [] body = true) (vs : List Nat) :
    ∃ w p, scan st (events l vs body) = some w.state ∧
      Inv l st p w (path l vs body).last ∧ (path l vs body).last.held.Nodup := by
  obtain ⟨_,_,beginning,src,init⟩ := start ctx r vs
  obtain ⟨w,ran,last⟩ := lowered ctx r src init (body := body) pass
  exact ⟨w,_,RecGrow.scan_append beginning ran,last,
    distinct (body := body) (c := .start l vs.length) pass (by simp [Cursor.start])⟩

theorem collapsed (ctx : Context st ns f) (r : Ready l st ns)
    (pass : valid l st [] body = true) (vs : List Nat) :
    ∃ u, f.advance (code l vs body) = some u ∧ u.env = transfer st.env l.box l.ret ∧
      u.table = st.table ∧ ∃ w : Stack, scan st (events l vs body) = some w.state ∧
        w.state.history.retain u.table = st.history := by
  obtain ⟨w,_,ran,inv,once⟩ := reached ctx r pass vs
  obtain ⟨uniq,bound,_⟩ := local_names inv once
  obtain ⟨mid,inner,head⟩ := Unwind.enter ctx ran
  obtain ⟨h,wf,proj⟩ := inner.heap
  have owns := inner.good.owns
  rw [← proj] at owns
  obtain ⟨env,k,typed,_,exit,final,_⟩ := cleanup_spec (locals l (path l vs body).last) wf owns
  have names := restored ctx r inv exit
  rw [RecGrow.cleanup_all uniq bound,proj,← inner.env,← inner.table] at typed
  let u : E.State := ⟨env,project k,final,fun x absent =>
    (frame_effect typed).2 x (mid.covers x absent)⟩
  have step : mid.advance ((locals l (path l vs body).last).map Instr.free) = some u :=
    Frame.advance_iff.mpr typed
  let dest : E.State := ⟨transfer st.env l.box l.ret,st.table,ctx.good.owns.transfer _ _,
    fun x absent => by rw [← ctx.table]; exact f.covers x absent⟩
  have eq : u = dest := Frame.same_frame names (by simp)
  have tables : u.table = st.table := eq ▸ (show dest.table = st.table from rfl)
  exact ⟨u,Target.cat head step,names,tables,w,ran,by rw [tables,inv.erase]⟩

variable {host : List Key} {hs : Cases Handler} {u : Program} {plan : RecChange.Plan}

def compile (host : List Key) (hs : Cases Handler) (u : Program) (b : Body) :
    Option RecChange.Plan := do
  let plan ← RecGrow.compile host hs u
  if valid u.layout plan.summary.entry [] b then return plan else none

theorem accepted (pass : compile host hs u body = some plan) :
    RecGrow.compile host hs u = some plan ∧ valid u.layout plan.summary.entry [] body = true := by
  obtain ⟨_,outer,eq⟩ := Option.bind_eq_some_iff.mp pass
  split at eq
  case isFalse => contradiction
  cases eq
  exact ⟨outer,by assumption⟩

def instantiate (u : Program) (plan : RecChange.Plan) (vs : List Nat) (b : Body) :=
  RecChange.instantiate u.outer plan (code u.layout vs b)

theorem checked (pass : compile host hs u body = some plan) (vs : List Nat) :
    (let piece := instantiate u plan vs body
     E.Capability.check host piece.code = some piece.plan) ∧
    ∃ g, Context plan.summary.out u.outer.root.exitNames g ∧
      Frame.start.advance (u.outer.root.ops ++ code u.layout vs body) = some g := by
  obtain ⟨outer,ok⟩ := accepted pass
  apply RecGrow.refinement outer (code u.layout vs body)
  intro frame ctx ready
  obtain ⟨g,step,names,_⟩ := collapsed ctx ready ok vs
  exact ⟨g,step,names⟩

theorem execution {t : Tag} {v : Aggregate.Value} {ks : List Key} {xs ys : List Instr}
    (pass : compile host hs u body = some plan) (vs : List Nat)
    (route : Loop.Route u.after xs (.ret t v)) (use : Run (hs.get t).body ys ks) :
    ∃ tail names, Resume.source tail = xs ∧
      Unwind.Complete host (instantiate u plan vs body) (hs.get t) v names
        ((u.outer.root.ops ++ code u.layout vs body) ++ tail) ys ks := by
  obtain ⟨check,_,exit,head⟩ := checked pass vs
  exact RecChange.execution_from (RecGrow.accepted (accepted pass).1).1 check exit head route use

-- 在同一次堆执行中，所有弹出未归还的节点和容器中的节点都恰好释放一次。
theorem lifetime (pass : compile host hs u body = some plan) (vs : List Nat) :
    let l := u.layout
    ∃ w : Stack, ∃ p h last k,
      Owner.run (u.outer.root.ops ++ (events l vs body).map Event.instr) = some (w.state.env,h) ∧
      Owner.run (u.outer.root.ops ++ code l vs body) = some (last,k) ∧
      Inv l plan.summary.entry p w (path l vs body).last ∧
      last l.ret = some p ∧ k.data p = h.data p ∧ k.epoch p = h.epoch p ∧
      (∀ x ∈ locals l (path l vs body).last, ∃ s, w.state.env x = some s ∧
        (h.data s).isSome = true ∧ (s,p) ∈ w.state.history.links ∧
        Bundle.release w.state.history.links w.state.table (.use (.slot p) .free) = none ∧
        last x = none ∧ k.data s = none ∧ k.epoch s = h.epoch s + 1) := by
  obtain ⟨outer,ok⟩ := accepted pass
  obtain ⟨abs,r,_⟩ := RecGrow.accepted outer
  obtain ⟨_,_,ctx,_,setup,_⟩ := RecChange.contexts (RecChange.accepted abs).2.1
  obtain ⟨w,p,scanned,inv,once⟩ := reached ctx r ok vs
  obtain ⟨uniq,bound,attached⟩ := local_names inv once
  obtain ⟨_,mid,head⟩ := Unwind.enter ctx scanned
  have wf : NoFuture {} := by intro _ _ _ bad; cases bad
  obtain ⟨_,h,ran,proj,safe⟩ := Owner.sound wf empty_ok
    (Frame.advance_iff.mp (Target.cat setup head))
  rw [mid.env] at ran
  rw [mid.table] at proj
  have owns := mid.good.owns
  rw [← proj] at owns
  obtain ⟨last,k,_,clean,exit,_⟩ := cleanup_spec (locals u.layout (path u.layout vs body).last) safe owns
  rw [RecGrow.cleanup_all uniq bound] at clean
  have notLocal : ¬ localSlot w.state.env (locals u.layout (path u.layout vs body).last) p := by
    rintro ⟨z,hz,hit⟩
    obtain ⟨_,src,edge⟩ := attached z hz
    rw [hit] at src
    cases src
    exact inv.ok.core.recorded.distinct edge rfl
  obtain ⟨data,epoch⟩ := exit.kept p notLocal
  refine ⟨w,p,h,last,k,ran,?_,inv,?_,data,epoch,?_⟩
  · unfold Owner.run code
    rw [← List.append_assoc,eval_append,ran]
    exact clean
  · rw [exit.names,ite_eq_right (fun mem => notLocal ⟨_,mem,inv.root⟩)]
    exact inv.root
  · intro x mem
    obtain ⟨s,hit,edge⟩ := attached x mem
    have live := (owns.cover s).mpr ⟨_,hit⟩
    exact ⟨s,hit,live,edge,Dynamic.blocked inv.ok edge,by simp [exit.names,mem],
      exit.freed s ⟨_,mem,hit⟩⟩

end SHITalgebra.L1.RecUse
