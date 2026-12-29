import SHITalgebra.Derived.L1.L1Direct
import SHITalgebra.Derived.L1.L1UnifiedParallel

/-! 两臂声明各自的输入、创建前缀和返回包。先准备资源，再交错整槽读写，
    最后将左右结果一次性交回。选择调度时不能改变返回目标或清理责任。 -/
namespace SHITalgebra.L1.UnifiedJoin
open Owner Creation
open Aggregate (leaves)
open Storage.SplitCommute (Tagged)
open Storage.Interleave (Shuffle)
open Unwind (Context)

structure Spec where
  left : Direct.Site
  right : Direct.Site
  work : UnifiedParallel.Arms

structure Site where
  spec : Spec
  trace : List Tagged
  order : Shuffle spec.work.parent spec.work.child trace

def Spec.serial (p : Spec) : Site := ⟨p,_,p.work.serial.order⟩

def Spec.schedule (p : Spec) (t : List Tagged) : Option Site :=
  if h : Shuffle p.work.parent p.work.child t then some ⟨p,t,h⟩ else none

-- 保留两臂边界。每臂只可使用自己的分配器，结果也须来自本臂。
def localOK (arm : Direct.Site) (events : List Split.Event) : Bool :=
  let locals := arm.locals
  arm.body.all (fun
    | .root .. => true
    | .alloc _ _ _ _ via => locals.contains via
    | _ => false) &&
  events.all (fun e => locals.contains e.addr || (arm.shared.contains e.addr && e.action == .read)) &&
  (leaves arm.result).all locals.contains

def Spec.pair (p : Spec) : Direct.Site where
  shared := p.left.shared ++ p.right.shared
  owned := .pair p.left.owned p.right.owned
  body := p.left.body ++ p.right.body
  result := .pair p.left.result p.right.result
  into := .pair p.left.into p.right.into

def Spec.ready (p : Spec) (st : State) : Bool :=
  decide (Direct.Ready st p.left) && decide (Direct.Ready st p.right) &&
  localOK p.left p.work.parent && localOK p.right p.work.child

def prepare (st : State) (permit : Instr → Bool) (owned : Name → Bool) (p : Spec) :
    Option (State × List Instr) := do
  guard (p.ready st)
  let mid ← scan st p.pair.body
  guard (UnifiedParallel.valid mid.env permit owned p.work)
  let (out,ops) ← Direct.lower st p.pair
  guard (ops.all permit)
  return (out,ops.drop p.pair.head.length)

def code (p : Spec) (t : List Tagged) (handoff : List Instr) :=
  p.pair.head ++ (UnifiedParallel.ops t ++ handoff)

def source (p : Spec) (t : List Tagged) :=
  code p t (Bundle.moves (p.left.fields ++ p.right.fields))

variable {st out : State} {ns : List Name} {f : E.State} {p : Spec}
  {permit : Instr → Bool} {owned : Name → Bool} {tail : List Instr} {t : List Tagged}

theorem prepared (pass : prepare st permit owned p = some (out,tail)) :
    p.ready st = true ∧ Direct.lower st p.pair = some (out,p.pair.head ++ tail) ∧
    (p.pair.head ++ tail).all permit = true ∧
    ∃ mid, scan st p.pair.body = some mid ∧
      UnifiedParallel.valid mid.env permit owned p.work = true ∧
      Unwind.unwind mid p.pair.locals p.pair.fields = some (out,tail) := by
  obtain ⟨_,gate,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨mid,scanned,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,allowed,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨_,ops⟩,call,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,auth,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨_,_,_,_,_,_,scanOK,clean,rfl⟩ := Direct.lowered call
  rw [scanned] at scanOK
  cases scanOK
  rw [List.drop_left]
  exact ⟨by simpa [guard] using gate,call,by simpa [guard] using auth,
    _,scanned,by simpa [guard] using allowed,clean⟩

-- 交接字段只由源码的两份结果布局决定。右臂最后一次写入可以先发生。
theorem fields (pass : prepare st permit owned p = some (out,tail)) :
    p.pair.fields = p.left.fields ++ p.right.fields := by
  have shape := (Direct.lowered (prepared pass).2.1).2.2.1
  change Unwind.connect (.pair p.left.result p.right.result)
    (.pair p.left.into p.right.into) = _ at shape
  rw [Unwind.connect] at shape
  obtain ⟨_,left,more⟩ := Option.bind_eq_some_iff.mp shape
  obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp more
  simp only [Direct.Site.fields,left,right,Option.getD_some] at *
  exact (Option.some.inj eq).symm

theorem visible (pass : prepare st permit owned p = some (out,tail)) :
    Resume.source (code p t tail) = source p t := by
  obtain ⟨_,_,_,_,_,_,clean⟩ := prepared pass
  unfold source code
  rw [Resume.source_append,Resume.source_append,UnifiedParallel.visible,
    Direct.source_unwind clean,fields pass]
  exact congrArg (· ++ _) (Resume.source_events p.pair.body)

-- 先确定交接后的上下文，再量化两臂的合法交错。
theorem common (ctx : Context st ns f) (pass : prepare st permit owned p = some (out,tail)) :
    ∃ g, Context out (ns ++ leaves p.pair.into) g ∧
      ∀ u, Shuffle p.work.parent p.work.child u →
        f.advance (code p u tail) = some g ∧ (code p u tail).all permit = true := by
  obtain ⟨_,call,allowed,mid,scanned,valid,_⟩ := prepared pass
  obtain ⟨g,after,step⟩ := Direct.advance ctx call
  obtain ⟨h,inner,start⟩ := Unwind.enter ctx scanned
  refine ⟨g,after,fun u order => ⟨?_,?_⟩⟩
  · have enter := Frame.advance_iff.mp start
    change evalWith Table.step f.env f.table p.pair.head = some (h.env,h.table) at enter
    have finish := Frame.advance_iff.mp step
    rw [eval_append,enter] at finish
    have endStep : h.advance tail = some g := Frame.advance_iff.mpr finish
    exact Target.cat start (Target.cat (UnifiedParallel.advance inner valid order) endStep)
  · obtain ⟨front,back⟩ := Bool.and_eq_true_iff.mp (List.all_append .. ▸ allowed)
    simp only [code,List.all_append,front,back,UnifiedParallel.authorized valid order, Bool.and_true]

-- 以准备好的名字读出初值，按左臂再右臂求出每个名字的预期结果。
def serialData (p : Spec) (env : Env) (start : Heap) :=
  let bytes : Split.Bytes := ⟨fun x => ((env x).bind start.data).getD 0,start.acc⟩
  ((p.work.parent ++ p.work.child).foldl Split.apply bytes).data

-- 对实际入口堆回放。before 是两臂都完成时的堆，交还保留结果及其祖先的
-- 槽位、数据与世代，未交还的局部资源在汇合处清理。
theorem delivered (ctx : Context st ns f) (pass : prepare st permit owned p = some (out,tail))
    (order : Shuffle p.work.parent p.work.child t)
    {h : Heap} (wf : NoFuture h) (entry : project h = st.table) :
    ∃ mid start before k,
      scan st p.pair.body = some mid ∧
      evalWith Heap.step st.env h p.pair.head = some (mid.env,start) ∧
      evalWith Heap.step mid.env start (UnifiedParallel.ops t) = some (mid.env,before) ∧
      evalWith Heap.step st.env h (code p t tail) = some (out.env,k) ∧
      project k = out.table ∧ NoFuture k ∧
      ResultExit.Delivered mid before p.pair.locals (p.left.fields ++ p.right.fields) out k ∧
      ∀ x y, (x,y) ∈ p.left.fields ++ p.right.fields →
        (out.env y).bind k.data = some (serialData p mid.env start x) := by
  obtain ⟨_,_,_,mid,scanned,valid,clean⟩ := prepared pass
  obtain ⟨g,inner,_⟩ := Unwind.enter ctx scanned
  obtain ⟨_,typed⟩ := scan_sound ctx.good scanned
  have owns := ctx.good.owns
  rw [← entry] at typed owns
  obtain ⟨_,start,head,same,safe⟩ := Owner.sound wf owns typed
  change evalWith Heap.step st.env h p.pair.head = some (mid.env,start) at head
  obtain ⟨before,done,data⟩ := UnifiedParallel.joined inner valid order safe same
  have ran := done.ran
  change evalWith Heap.step g.env start (UnifiedParallel.ops t) = some (g.env,before) at ran
  rw [inner.env] at ran
  obtain ⟨_,k,finish,proj,ok,kept⟩ :=
    Unwind.delivered inner.good done.safe (done.proj.trans inner.table) clean
  rw [fields pass] at kept
  refine ⟨mid,start,before,k,scanned,head,ran,?_,proj,ok,kept,?_⟩
  · rw [code,eval_append,head]
    change evalWith Heap.step mid.env start (UnifiedParallel.ops t ++ tail) = _
    rw [eval_append,ran]
    exact finish
  · intro x y mem
    obtain ⟨s,old,_,_,dst,keeps⟩ := kept.2.1 x y mem
    obtain ⟨live,eq,_⟩ := keeps s .self
    have value := congrFun data x
    simp only [E.Dep.Flow.Parallel.values,Unwind.cursor,inner.env] at value
    change ((mid.env x).bind before.data).getD 0 = serialData p mid.env start x at value
    rw [dst,Option.bind_some,← value,old,Option.bind_some,← eq]
    change (k.data s).isSome = true at live
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp live
    rw [hv]
    rfl

theorem local_results (pass : prepare st permit owned p = some (out,tail)) :
    (∀ x ∈ leaves p.left.result, x ∈ p.left.locals) ∧
    (∀ x ∈ leaves p.right.result, x ∈ p.right.locals) := by
  have ok := (prepared pass).1
  simp only [Spec.ready,localOK,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
  exact ⟨ok.1.2.2,ok.2.2⟩

end SHITalgebra.L1.UnifiedJoin
