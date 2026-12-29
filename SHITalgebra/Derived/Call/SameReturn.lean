import SHITalgebra.Core.Call.Summary
import SHITalgebra.Derived.Call.RecursiveCall

/-! 单个独占参数的共同归还契约。调用点只看布局要求及参数权限。
普通调用经返回名交还，递归调用由外部帧接回。只约束返回后的资源效果。 -/
namespace SHITalgebra.Owner.SameReturn
open RecursiveCall (Site)
open Nested (Plan Schedule Program)

-- 普通调用的内部名字已对齐到调用者，递归组的局部帧独立。
inductive Layout where
  | fixed (formal : Name) (q : Summary.Contract)
  | isolated

def link (layout : Layout) (f : Frame []) (l : Borrow.Loans) (p : Site) : Option Slot :=
  match layout with
  | .isolated => RecursiveCall.prepare f l p
  | .fixed x q =>
    if p.name = x ∧ q.matchesEntry f ∧ q.layout.names.all l.available then
      RecursiveCall.prepare f l p
    else none

structure Returned (f : Frame []) (p : Site) (s : Slot) (h k : Heap) : Prop where
  same : project k = f.table
  safe : NoFuture k
  bound : f.env p.name = some s
  identity : k.epoch s = h.epoch s
  others : Call.Intact f p.boundary h f.env k

variable {f : Frame []} {l : Borrow.Loans} {p : Site} {h k : Heap} {s : Slot}
  {x y : Name} {q : Summary.Contract} {plan : Plan} {input : Frame []}
  {w : Summary.Layout} {body : Program}

-- 参数只允许经形参名和返回名流动，局部临时量仍可正常生成和清理。
def protect (x y : Name) : Instr → Bool
  | .create a _ _ | .free a => !(a == x || a == y)
  | .move a b => (a == x || a == y) == (b == x || b == y)
  | _ => true

def fits (x y : Name) (q : Summary.Contract) (plan : Plan) : Bool :=
  q.layout.names.contains x && q.layout.names.contains y && (q.input.env y).isNone &&
    q.layout.names.all (fun z => q.output.env z == transfer q.input.env x y z) &&
    Call.inspect (protect x y) plan

def compile (w : Summary.Layout) (x : Name) (input : Frame []) (body : Program) := do
  let (q,plan) ← Summary.compile w (.owned x) input body
  guard (fits x body.ret q plan)
  return (q,plan)

theorem compiled (built : compile w x input body = some (q,plan)) :
    Summary.compile w (.owned x) input body = some (q,plan) ∧
    q.arg = .owned x ∧ fits x body.ret q plan = true := by
  unfold compile at built
  obtain ⟨⟨c,pl⟩,pass,next⟩ := Option.bind_eq_some_iff.mp built
  simp [guard,Option.bind_eq_some_iff] at next
  obtain ⟨fit,rfl,rfl⟩ := next
  refine ⟨pass,?_,fit⟩
  unfold Summary.compile at pass
  obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp pass
  dsimp only at eq
  split at eq
  · cases eq; rfl
  · contradiction

-- 即使经过若干次名字交换，活实例仍处于受保护的两个名字之中。
private theorem carry {e out : Env} {t : Table} {code : List Instr} {z : Name}
    (wf : NoFuture h) (owns : OwnOK e (project h)) (src : e z = some s)
    (tracked : z = x ∨ z = y) (guarded : code.all (protect x y) = true)
    (typed : evalWith Table.step e (project h) code = some (out,t))
    (ran : evalWith Heap.step e h code = some (out,k)) :
    k.epoch s = h.epoch s := by
  induction code generalizing e h z with
  | nil => cases ran; rfl
  | cons i rest ih =>
    rw [← List.singleton_append,eval_append] at typed ran
    obtain ⟨⟨mid,u⟩,first,tail⟩ := Option.bind_eq_some_iff.mp typed
    obtain ⟨valid,h',exec,proj,safe⟩ := Owner.sound wf owns first
    rw [exec] at ran
    subst u
    obtain ⟨one,later⟩ := Bool.and_eq_true_iff.mp guarded
    have follow : ∀ a, mid a = some s → (a = x ∨ a = y) → k.epoch s = h'.epoch s :=
      fun _ ha mem => ih safe valid ha mem later tail ran
    cases i with
    | move a b =>
      cases ha : e a <;> cases hb : e b <;> simp [evalWith,lower,resolve,ha,hb,execute] at exec
      obtain ⟨rfl,rfl⟩ := exec
      apply follow (swap a b z)
      · simp [transfer,swap_twice,src]
      · have both := Bool.eq_iff_iff.mp (eq_of_beq one : (a == x || a == y) = (b == x || b == y))
        simp at both
        unfold swap
        split <;> grind
    | create _ _ _ | free _ | read _ | write _ _ =>
      obtain ⟨m,runAt,here,epoch,_⟩ := Borrow.stable (freeze := false) wf owns src (by
        intro j mem
        simp at mem
        subst j
        simp [protect] at one
        simp [Borrow.Protect]
        all_goals grind) first
      rw [exec] at runAt
      cases runAt
      exact (follow z here tracked).trans epoch

-- 归还名在入口为空，普通函数返回时只交换这两个名字，投影表不变。
private theorem fixed_link (built : compile w x input body = some (q,plan))
    (site : link (.fixed x q) f l p = some s) :
    p.name = x ∧ f.env x = some s ∧ f.env body.ret = none ∧
    Summary.link q f p.keep p.links =
      some (transfer f.env x body.ret,f.table) := by
  obtain ⟨pass,arg,accepted⟩ := compiled built
  simp only [fits,Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨⟨hx,hy⟩,free⟩,agrees⟩,_⟩ := accepted
  have mx := List.contains_iff_mem.mp hx
  have my := List.contains_iff_mem.mp hy
  simp only [link] at site
  split at site
  · rename_i guard
    obtain ⟨same,matchIn,_⟩ := guard
    obtain ⟨_,sep,src⟩ := RecursiveCall.prepared site
    rw [same] at src
    have separate : Call.Separate f ⟨p.keep,q.arg,p.links⟩ := by
      simpa [arg,RecursiveCall.Site.boundary,same] using sep
    let e := q.layout.env f q.output.env
    let t := q.layout.table f q.output.table
    have linked : Summary.link q f p.keep p.links = some (e,t) := by
      simp [Summary.link,matchIn,separate,e,t]
    have before := (Summary.linked linked).2.1
    have fresh : f.env body.ret = none := by
      simpa [Summary.Layout.env,my,Option.isNone_iff_eq_none.mp free] using
        (congrFun before body.ret).symm
    have names : e = transfer f.env x body.ret := by
      funext z
      by_cases hz : z ∈ q.layout.names
      · have atZ := eq_of_beq (List.all_eq_true.mp agrees z hz)
        have inside : swap x body.ret z ∈ q.layout.names := by
          unfold swap
          split <;> first | assumption | split <;> assumption
        have prior := congrFun before (swap x body.ret z)
        simp only [Summary.Layout.env,ite_eq_left inside] at prior
        simp [e,Summary.Layout.env,hz,atZ,transfer,prior]
      · have nx : z ≠ x := fun eq => hz (eq ▸ mx)
        have ny : z ≠ body.ret := fun eq => hz (eq ▸ my)
        simp [e,Summary.Layout.env,hz,transfer,swap,nx,ny]
    let v : Summary.Verified := ⟨q,⟨w,.owned x,input,body,plan,pass⟩⟩
    obtain ⟨owns,refs⟩ := Summary.exit_ok (v := v) linked
    let actual : Frame [] := ⟨e,t,owns,fun a _ => refs a⟩
    let wanted : Frame [] := ⟨transfer f.env x body.ret,f.table,f.owns.transfer x body.ret,f.covers⟩
    have eq : actual = wanted := Frame.same_frame names (by simp)
    have tables : t = f.table := congrArg Frame.table eq
    exact ⟨same,src,fresh,by rw [linked,names,tables]⟩
  · contradiction

-- 调用者接到的是同一名字。直接调用恢复名字时不需要复制载荷。
def directCode (plan : Plan) (cs : Schedule) (ret x : Name) :=
  (Nested.run plan [cs]).code ++ [.move ret x]

theorem direct (wf : NoFuture h) (entry : project h = f.table)
    (built : compile w x input body = some (q,plan))
    (site : link (.fixed x q) f l p = some s) (cs : Schedule) :
    ∃ k, evalWith Heap.step f.env h (directCode plan cs body.ret x) = some (f.env,k) ∧
      Returned f p s h k := by
  obtain ⟨pass,arg,accept⟩ := compiled built
  obtain ⟨same,src,fresh,linked⟩ := fixed_link built site
  obtain ⟨out,ran,proj,_,safe,intact⟩ := Summary.returned wf entry pass linked cs
  have typed := Summary.path_checked pass linked cs
  have own : OwnOK f.env (project h) := entry.symm ▸ f.owns
  have guard := Call.inspect_sound (Bool.and_eq_true_iff.mp accept).2 [cs]
  have identity := carry wf own src (Or.inl rfl) guard (by rw [entry]; exact typed) ran
  obtain ⟨_,_,gone,now,other⟩ := move_spec f.owns src fresh
  have back : transfer (transfer f.env x body.ret) body.ret x = f.env := by
    funext z
    have symm : swap body.ret x z = swap x body.ret z := by unfold swap; split <;> grind
    simp only [transfer,symm,swap_twice]
  refine ⟨out,?_,proj,safe,by rw [same]; exact src,identity,?_⟩
  · rw [directCode,eval_append,ran]
    simpa [back] using move_unchanged Heap.step out now gone
  · rw [arg] at intact
    intro z r bound reserved
    have keep : Call.reserved f ⟨p.keep,.owned x,p.links⟩ r = true := by
      simpa [RecursiveCall.Site.boundary,same] using reserved
    exact ⟨bound,(intact z r bound keep).2⟩

-- 递归前缀只有在栈确实清空后才能提供同一份归还结论。
theorem recursive {n : Nat} {g : Recursion.Group n} {j : Fin n} {bits : List Bool}
    {out : RecursiveArg.Arg} (wf : NoFuture h) (entry : project h = f.table)
    (checked : RecursiveArg.checkGroup g = true) (site : link .isolated f l p = some s)
    (ran : RecursiveCall.invoke g j f h l p bits = some (.returned out)) :
    out.env = f.env ∧ Returned f p s h out.heap := by
  obtain ⟨names,proj,_,safe,intact,epoch,_⟩ := RecursiveCall.returned wf entry checked site ran
  rw [names] at intact
  exact ⟨names,proj,safe,(RecursiveCall.prepared site).2.2,congrFun epoch s,intact⟩

-- 以下定理不再依赖调用方式、函数体、调度或返回名。
theorem Returned.other (ok : Returned f p s h k) {z r : Nat}
    (bound : f.env z = some r) (different : z ≠ p.name) :
    k.epoch r = h.epoch r ∧ k.data r = h.data r := by
  have spare := (Call.reserved_iff (d := p.boundary) bound).mpr
    (by simp [RecursiveCall.Site.boundary,Aggregate.leaves,different])
  exact (ok.others z r bound spare).2

theorem continueFrom (same : project k = f.table) (safe : NoFuture k)
    {tail : List Instr} {last : Frame []} (typed : f.advance tail = some last) :
    ∃ after, evalWith Heap.step f.env k tail = some (last.env,after) ∧
      project after = last.table ∧ OwnOK last.env (project after) ∧ NoFuture after := by
  have own : OwnOK f.env (project k) := same.symm ▸ f.owns
  obtain ⟨owns,after,ran,proj,final⟩ := Owner.sound safe own
    (by rw [same]; exact Frame.advance_iff.mp typed :
      evalWith Table.step f.env (project k) tail = some (last.env,last.table))
  exact ⟨after,ran,proj,proj.symm ▸ owns,final⟩

theorem Returned.continueWith (ok : Returned f p s h k)
    {tail : List Instr} {last : Frame []} (typed : f.advance tail = some last) :
    ∃ after, evalWith Heap.step f.env k tail = some (last.env,after) ∧
      project after = last.table ∧ OwnOK last.env (project after) ∧ NoFuture after :=
  continueFrom ok.same ok.safe typed

theorem Returned.compose {mid : Heap} (first : Returned f p s h mid)
    (second : Returned f p s mid k) : Returned f p s h k := by
  refine ⟨second.same,second.safe,second.bound,second.identity.trans first.identity,?_⟩
  intro z r bound keep
  obtain ⟨_,gen,data⟩ := first.others z r bound keep
  obtain ⟨_,gen',data'⟩ := second.others z r bound keep
  exact ⟨bound,gen'.trans gen,data'.trans data⟩

end SHITalgebra.Owner.SameReturn
