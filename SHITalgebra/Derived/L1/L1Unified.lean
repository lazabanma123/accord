import SHITalgebra.Derived.L1.L1UnifiedRec
import SHITalgebra.Derived.L1.L1UnifiedChange
import SHITalgebra.Derived.L1.L1UnifiedContainer
import SHITalgebra.Derived.L1.L1UnifiedViews
import SHITalgebra.Derived.L1.L1UnifiedParallel
import SHITalgebra.Derived.L1.L1UnifiedChannel
import SHITalgebra.Derived.L1.L1UnifiedJoin

/-! 已解析的顺序 L1。调用者、函数体和两条结果后段共用 Body。
    每个子树从当前所有者和分配历史继续，只有最外层返回才要求空表。 -/
namespace SHITalgebra.L1.Unified
open Owner Creation
open Owner.Aggregate (Value leaves)
open Owner.Dispatch (Tag Cases)
open E.Capability (Key Trace)
open Unwind (Context Piece Handler)
open Loop (Exit KontAt EdgesAt ReadyAt GoodAt)

structure Signature where
  shared : List Name := []
  owned : Value := .plain
  into : Cases Value := ⟨.plain,.plain⟩

inductive Body where
  | leave (dest : Exit)
  | step (events : List Event) (rest : Body)
  | direct (site : Direct.Site) (rest : Body)
  | recursive (site : UnifiedRec.Site) (rest : Body)
  | changeArgs (site : UnifiedChange.Site) (rest : Body)
  | container (layout : RecGrow.Layout) (values : List Nat) (use : RecUse.Body) (rest : Body)
  | takeLast (layout : RecGrow.Layout) (slot : Slot) (input : TakeLast.Input) (found empty : Body)
  | parReturn (site : UnifiedJoin.Site) (rest : Body)
  | channel (site : UnifiedChannel.Site) (rest : Body)
  | parallel (site : UnifiedParallel.Site) (rest : Body)
  | view (site : UnifiedViews.Site) (rest : Body)
  | lexical (stmt : Stmt) (rest : Body)
  | branch (test : Name) (yes no : Body)
  | scope (inner next : Body)
  | loop (test : Name) (inner next : Body)
  | call (sig : Signature) (callee ok err : Body)

def Signature.site (sig : Signature) (callee ok err : Body) : Callee.SiteF Body :=
  ⟨sig.shared,sig.owned,callee,⟨sig.into.ok,ok⟩,⟨sig.into.err,err⟩⟩

-- 子调用可以继续分享读权限，只有当前可移交的名字才能转给下一层。
structure Access where
  permit : Instr → Bool
  owned : Name → Bool

def unrestricted : Access := ⟨fun _ => true,fun _ => true⟩

def inside (st : State) (a : Callee.SiteF Body) : Access :=
  ⟨Callee.access st a,fun x => (Direct.keep st a.args x).isNone⟩

def Access.args (a : Access) (site : Direct.Site) :=
  (leaves site.owned).all a.owned && site.shared.all (fun x => a.permit (.read x))

-- 分配事件擦除后只剩 create，因此在此核对分配器本身。
def Access.event (a : Access) (e : Event) :=
  a.permit e.instr && match e with
    | .alloc _ _ _ _ via => a.owned via
    | _ => true

-- 词法片段没有通用调用。连临时移交和隐式清理都检查访问权限。
def Access.inspect (a : Access) : E.Plan → Bool
  | .block ops => ops.all a.permit
  | .seq l r | .branch l r => a.inspect l && a.inspect r
  | .loop b => a.inspect b
  | .call .. | .mixed .. => false

-- 整组检查声明和分配器，即使某个参数没有出现在最终投影里也不能越权。
def Access.group (a : Access) (site : UnifiedChange.Site) :=
  let allowed := fun s : Direct.Site => a.args s && s.body.all a.event
  (List.finRange site.count).all fun j =>
    let proc := site.defs j
    allowed proc.base && allowed proc.down && allowed proc.up

variable {α : Type}

def before (piece : Piece) (edges : EdgesAt α) : EdgesAt α :=
  fun i => (edges i).map piece.seq

def elements (l : RecGrow.Layout) (ops : List Instr) : Piece :=
  {Piece.block ops with bytes := .elements l.box l.base}

private theorem prefixedElements {f g : E.State} {ops : List Instr} {host : List Key}
    {target : α → E.State} {a : EdgesAt α} (l : RecGrow.Layout)
    (step : f.advance ops = some g) (ok : ReadyAt host target g a) :
    ReadyAt host target f (before (elements l ops) a) := by
  intro i r pass
  obtain ⟨q,found,eq⟩ := Option.map_eq_some_iff.mp pass
  subst r
  exact (Unwind.block_checked step).seq (ok i q found)

-- 只拦截被调者的 return。交接用调用入口的权限，后段恢复调用者的权限。
abbrev Next (α : Type) := State → List Name → Option (EdgesAt α)

def resume (st : State) (outer : List Name) (site : Callee.SiteF Body)
    (next : Cases (Next α)) : KontAt α
  | .jump _, _, _ => none
  | .ret t v, mid, ns => do
    let (out,ops) ← Callee.handoff st outer site t v mid ns
    return Loop.prepend ops (← next.get t out (ns ++ leaves (site.arms.get t).into))

def emit {α : Type} (host : List Key) (a : Access) (st : State) (ns : List Name)
    (k : KontAt α) : Body → Option (EdgesAt α)
  | .leave d => k d st ns
  | .step es rest => do
    guard (es.all a.event)
    let mid ← scan st es
    let ops := es.map Event.instr
    return Loop.prepend ops (← emit host a mid (ns ++ bindings ops) k rest)
  | .direct site rest => do
    guard (a.args site && site.body.all a.event)
    let (mid,ops) ← Direct.lower st site
    guard (ops.all a.permit)
    return Loop.prepend ops (← emit host a mid (ns ++ leaves site.into) k rest)
  | .recursive site rest => do
    if site.Accepts st ∧ a.args site.args = true ∧ site.events.all a.event = true then
      return before site.summary (← emit host a st ns k rest)
    else none
  | .changeArgs site rest => do
    let (out,piece) ← UnifiedChange.lower st ns site
    guard (a.group site && a.inspect piece.plan)
    return before piece (← emit host a out (site.names ns) k rest)
  | .container l vs b rest => do
    if a.owned l.box = true ∧ UnifiedContainer.Valid l st ns b then
      let tail ← emit host a (TakeLast.moved l st) (ns ++ [l.ret]) k rest
      return before (elements l (RecUse.code l vs b)) tail
    else none
  | .takeLast l s input found empty => do
    if a.owned l.box = true ∧ TakeLast.ReadyIn l s st ns then
      let p ← st.env l.box
      let u := UnifiedContainer.take l s
      let names := TakeLast.exitNames l ns
      let yes ← emit host a (TakeLast.summary u st p .ok) names k found
      let no ← emit host a (TakeLast.summary u st p .err) names k empty
      let left := before (elements l (TakeLast.code u (UnifiedContainer.success input))) yes
      let right := before (elements l (TakeLast.code u .empty)) no
      return fun i => Loop.choose (left i) (right i)
    else none
  | .parReturn site rest => do
    guard (a.args site.spec.pair && site.spec.pair.body.all a.event)
    let (out,handoff) ← UnifiedJoin.prepare st a.permit a.owned site.spec
    let next ← emit host a out (ns ++ leaves site.spec.pair.into) k rest
    return Loop.prepend (UnifiedJoin.code site.spec site.trace handoff) next
  | .channel site rest => do
    let (start,out) ← UnifiedChannel.prepare st a.owned site.spec
    let code ← UnifiedChannel.choose site.spec start site.actions
    guard (code.all a.permit)
    return Loop.prepend code (← emit host a out ns k rest)
  | .parallel site rest => do
    if UnifiedParallel.valid st.env a.permit a.owned site.arms then
      return Loop.prepend (UnifiedParallel.ops site.trace) (← emit host a st ns k rest)
    else none
  | .view site rest => do
    let root := site.window.root
    let q ← UnifiedViews.lower st (a.permit (.read root)) (a.owned root) site
    return before q.piece (← emit host a st ns k rest)
  | .lexical s rest => do
    if L1.valid st.env st.table.live host s && a.inspect (L1.layout s) then
      return before (.stmt s) (← emit host a st ns k rest)
    else none
  | .branch x l r => do
    if (st.env x).isSome && a.permit (.read x) then
      let left ← emit host a st ns k l
      let right ← emit host a st ns k r
      return Loop.prepend [.read x] (fun i => Loop.choose (left i) (right i))
    else none
  | .scope inner next =>
    emit host a st ns (Loop.onLeave st ns k (emit host a st ns k next)) inner
  | .loop x inner next => do
    if (st.env x).isSome && a.permit (.read x) then
      let tail ← emit host a st ns k next
      let back ← emit host a st ns (Loop.onLoop st ns k tail) inner
      return Loop.nested x back tail
    else none
  | .call sig callee ok err =>
    let site := sig.site callee ok err
    if Direct.Ready st site.args ∧ a.args site.args = true then
      let next : Cases (Next α) := ⟨fun out names => emit host a out names k ok,
                                    fun out names => emit host a out names k err⟩
      emit host (inside st site) st ns (resume st ns site next) callee
    else none

variable {host : List Key} {st : State} {ns : List Name} {f : E.State} {a : Access}
  {target : α → E.State} {k : KontAt α} {edges : EdgesAt α} {body : Body}

-- 两臂交错只改变读写的排列。交接代码、结果上下文与后段检查均可共用。
theorem par_return_exit {site : UnifiedJoin.Site} {rest : Body}
    (ctx : Context st ns f) (pass : emit host a st ns k (.parReturn site rest) = some edges) :
    ∃ out g handoff next,
      UnifiedJoin.prepare st a.permit a.owned site.spec = some (out,handoff) ∧
      Context out (ns ++ leaves site.spec.pair.into) g ∧
      emit host a out (ns ++ leaves site.spec.pair.into) k rest = some next ∧
      edges = Loop.prepend (UnifiedJoin.code site.spec site.trace handoff) next ∧
      ∀ t (order : Storage.Interleave.Shuffle site.spec.work.parent site.spec.work.child t),
        f.advance (UnifiedJoin.code site.spec t handoff) = some g ∧
        emit host a st ns k (.parReturn ⟨site.spec,t,order⟩ rest) =
          some (Loop.prepend (UnifiedJoin.code site.spec t handoff) next) := by
  rw [emit] at pass
  obtain ⟨_,gate,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨⟨out,handoff⟩,prep,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨next,ran,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨g,after,all⟩ := UnifiedJoin.common ctx prep
  refine ⟨out,g,handoff,next,prep,after,ran,rfl,fun t order => ⟨(all t order).1,?_⟩⟩
  rw [emit,gate]
  simp [prep,ran]

-- 投递、拒发和取消产生不同的指令序列。选择任何获准且已结清的调度时，
-- 前段保留真实的 move 与 free，后段使用同一个所有者表和分配历史。
theorem channel_exit {site : UnifiedChannel.Site} {rest : Body}
    (ctx : Context st ns f) (pass : emit host a st ns k (.channel site rest) = some edges) :
    ∃ start out g code tail,
      UnifiedChannel.prepare st a.owned site.spec = some (start,out) ∧
      Context out ns g ∧ f.advance code = some g ∧
      Resume.source code = UnifiedChannel.source site.spec.queue site.actions ∧
      emit host a out ns k rest = some tail ∧ edges = Loop.prepend code tail ∧
      ∀ t xs, UnifiedChannel.choose site.spec start t = some xs → xs.all a.permit = true →
        f.advance xs = some g ∧
        emit host a st ns k (.channel ⟨site.spec,t⟩ rest) = some (Loop.prepend xs tail) := by
  rw [emit] at pass
  obtain ⟨⟨start,out⟩,prep,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨code,selected,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨tail,next,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨g,after,all⟩ := UnifiedChannel.common ctx prep
  obtain ⟨step,src,_⟩ := all _ _ selected
  refine ⟨start,out,g,code,tail,prep,after,step,src,next,rfl,?_⟩
  intro t xs pick gate
  refine ⟨(all t xs pick).1,?_⟩
  simp [emit,prep,pick,gate,guard,next,-List.all_eq_true]

-- 两臂都完成后才能执行后段。替换交错只改这一块的整槽轨迹，后段直接复用。
theorem parallel_exit {site : UnifiedParallel.Site} {rest : Body}
    (ctx : Context st ns f) (pass : emit host a st ns k (.parallel site rest) = some edges) :
    UnifiedParallel.valid st.env a.permit a.owned site.arms = true ∧
    ∃ tail, emit host a st ns k rest = some tail ∧
      edges = Loop.prepend (UnifiedParallel.ops site.trace) tail ∧
      ∀ t (order : Storage.Interleave.Shuffle site.arms.parent site.arms.child t),
        f.advance (UnifiedParallel.ops t) = some f ∧
        (UnifiedParallel.ops t).all a.permit = true ∧
        emit host a st ns k (.parallel ⟨site.arms,t,order⟩ rest) =
          some (Loop.prepend (UnifiedParallel.ops t) tail) := by
  rw [emit] at pass
  split at pass
  case isFalse => contradiction
  rename_i valid
  obtain ⟨tail,next,eq⟩ := Option.bind_eq_some_iff.mp pass
  cases eq
  refine ⟨valid,tail,next,rfl,fun t order => ⟨UnifiedParallel.advance ctx valid order,
    UnifiedParallel.authorized valid order,?_⟩⟩
  rw [emit,ite_eq_left valid,next]
  rfl

-- 每个可达出口携带同一份检查过的字节事件，后段沿用原上下文。
theorem view_exit {site : UnifiedViews.Site} {rest : Body} {i : α} {piece : Piece}
    (ctx : Context st ns f) (pass : emit host a st ns k (.view site rest) = some edges)
    (hit : edges i = some piece) :
    ∃ q tail next,
      UnifiedViews.lower st (a.permit (.read site.window.root)) (a.owned site.window.root) site = some q ∧
      st.env site.window.root = some q.slot ∧
      emit host a st ns k rest = some tail ∧ tail i = some next ∧
      piece = q.piece.seq next ∧
      piece.bytes = .seq (.window q.slot (site.layout.block q.slot) q.events
        (st.history.created.map fun s => (s,site.layout.block s))) next.bytes := by
  rw [emit] at pass
  obtain ⟨q,ok,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨tail,ran,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨next,found,eq⟩ := Option.map_eq_some_iff.mp hit
  subst piece
  obtain ⟨_,_,root,_,_,_,blocks,slots,_⟩ := UnifiedViews.checked ctx ok
  exact ⟨q,tail,next,ok,root,ran,found,rfl,by simp [Piece.seq,UnifiedViews.Plan.piece,blocks,slots]⟩

def Continues (host : List Key) (target : α → E.State) (next : Next α) : Prop :=
  ∀ {mid names frame tail}, Context mid names frame → next mid names = some tail →
    ReadyAt host target frame tail

theorem resumed {site : Callee.SiteF Body} {yes no : Next α}
    (ok : Continues host target yes) (err : Continues host target no) :
    GoodAt host target (resume st ns site ⟨yes,no⟩) := by
  intro mid names frame tail d ctx pass
  cases d with
  | jump => contradiction
  | ret t v =>
    obtain ⟨⟨_,_⟩,hand,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,next,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,after,step⟩ := Callee.advance ctx hand
    cases t with
    | ok => exact Loop.prefixed step (ok after next)
    | err => exact Loop.prefixed step (err after next)

-- 归纳假设允许非空入口和任意外层出口。循环增加回边，调用换掉返回目标。
theorem emitted (ctx : Context st ns f) (good : GoodAt host target k)
    (pass : emit host a st ns k body = some edges) : ReadyAt host target f edges := by
  induction body generalizing α a st ns f with
  | leave => exact good ctx pass
  | step es rest ih =>
    rw [emit] at pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,scanned,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,inner,step⟩ := Unwind.enter ctx scanned
    exact Loop.prefixed step (ih inner good tail)
  | direct site rest ih =>
    rw [emit] at pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨⟨_,_⟩,call,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,inner,step⟩ := Direct.advance ctx call
    exact Loop.prefixed step (ih inner good tail)
  | recursive site rest ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i valid
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    intro i piece hit
    obtain ⟨_,found,eq⟩ := Option.map_eq_some_iff.mp hit
    subst piece
    exact (UnifiedRec.checked ctx valid.1).seq (ih ctx good tail i _ found)
  | changeArgs site rest ih =>
    rw [emit] at pass
    obtain ⟨⟨_,_⟩,call,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,after,ok⟩ := UnifiedChange.checked (host := host) ctx call
    intro i piece hit
    obtain ⟨_,found,eq⟩ := Option.map_eq_some_iff.mp hit
    subst piece
    exact ok.seq (ih after good tail i _ found)
  | container l vs b rest ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i gate
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    obtain ⟨_,inner,step⟩ := UnifiedContainer.session ctx gate.2 vs
    exact prefixedElements l step (ih inner good tail)
  | takeLast l s input found empty ih jh =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i gate
    obtain ⟨_,src,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,yes,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,no,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,left,up⟩ := UnifiedContainer.taken ctx gate.2 src (UnifiedContainer.success input)
    rw [UnifiedContainer.success_tag] at left
    obtain ⟨_,right,down⟩ := UnifiedContainer.taken ctx gate.2 src .empty
    exact Loop.merged (prefixedElements l up (ih left good yes)) (prefixedElements l down (jh right good no))
  | parReturn site rest ih =>
    obtain ⟨_,_,_,_,_,after,next,rfl,all⟩ := par_return_exit ctx pass
    exact Loop.prefixed (all _ site.order).1 (ih after good next)
  | channel site rest ih =>
    obtain ⟨_,_,_,_,_,_,after,step,_,next,rfl,_⟩ := channel_exit ctx pass
    exact Loop.prefixed step (ih after good next)
  | parallel site rest ih =>
    obtain ⟨_,tail,next,rfl,all⟩ := parallel_exit ctx pass
    exact Loop.prefixed (all _ site.order).1 (ih ctx good next)
  | view site rest ih =>
    intro i piece hit
    obtain ⟨q,tail,next,_,_,ran,found,rfl,_⟩ := view_exit ctx pass hit
    have step : f.advance [] = some f := Frame.advance_iff.mpr rfl
    exact (Unwind.block_checked step).seq (ih ctx good ran i next found)
  | lexical stmt rest ih =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i valid
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp pass
    cases eq
    intro i piece hit
    obtain ⟨_,found,eq⟩ := Option.map_eq_some_iff.mp hit
    subst piece
    exact (Unwind.statement ctx (Bool.and_eq_true_iff.mp valid).1).seq (ih ctx good tail i _ found)
  | branch x l r ih jh =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i valid
    obtain ⟨_,left,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact Loop.prefixed (Unwind.read_step ctx (Bool.and_eq_true_iff.mp valid).1)
      (Loop.merged (ih ctx good left) (jh ctx good right))
  | scope inner next ih jh =>
    rw [emit] at pass
    refine ih ctx ?_ pass
    intro s names frame r d inner link
    cases d with
    | ret => exact good inner link
    | jump flow =>
      cases flow with
      | continueLoop | breakLoop => exact good inner link
      | fallthrough =>
        obtain ⟨_,done,more⟩ := Option.bind_eq_some_iff.mp link
        obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
        cases eq
        exact Loop.prefixed (Resume.restored ctx inner done).2 (jh ctx good tail)
  | loop x inner next ih jh =>
    rw [emit] at pass
    split at pass
    case isFalse => contradiction
    rename_i valid
    obtain ⟨_,tail,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,back,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have after := jh ctx good tail
    exact Loop.nested_ok (Unwind.read_step ctx (Bool.and_eq_true_iff.mp valid).1)
      (ih ctx (Loop.inner_ok ctx good after) back) after
  | call sig callee ok err ih left right =>
    simp only [emit] at pass
    split at pass
    case isFalse => contradiction
    refine ih ctx (resumed ?_ ?_) pass
    · intro _ _ _ _ after compiled
      exact left after good compiled
    · intro _ _ _ _ after compiled
      exact right after good compiled

def lower (host : List Key) (hs : Cases Handler) (body : Body) : Option Piece := do
  let edges ← emit host unrestricted {} [] (Control.finish host hs) body
  edges ()

variable {hs : Cases Handler} {piece : Piece} {xs ys : List Instr} {ks : List Key}

theorem checked (pass : lower host hs body = some piece) :
    E.Capability.check host piece.code = some piece.plan := by
  obtain ⟨_,built,edge⟩ := Option.bind_eq_some_iff.mp pass
  have ok := emitted Unwind.start Control.finish_ok built () piece edge
  exact E.Capability.checked.mpr ⟨E.Program.check_iff.mpr ok.resource,ok.grants⟩

theorem safe_prefix {full : Bool} (pass : lower host hs body = some piece)
    (seen : Trace piece.code piece.plan xs ks full) (cut : List.IsPrefix ys xs) :
    (∀ k ∈ ks, k ∈ host) ∧
    Owner.SafeRun ys :=
  E.Capability.safe_prefix (checked pass) seen cut

theorem closed (pass : lower host hs body = some piece)
    (seen : Trace piece.code piece.plan xs ks true) :
    (∀ k ∈ ks, k ∈ host) ∧
    Owner.ClosedRun xs :=
  E.Capability.closed (checked pass) seen

-- 原有的结构化控制流片段可逐节点嵌入。成功与失败都必须与旧入口一致。
def embed : Loop.Body → Body
  | .leave d => .leave d
  | .step es k => .step es (embed k)
  | .direct site k => .direct site (embed k)
  | .scope l r => .scope (embed l) (embed r)
  | .branch x l r => .branch x (embed l) (embed r)
  | .loop x l r => .loop x (embed l) (embed r)

theorem emit_embed (p : Loop.Body) :
    emit host unrestricted st ns k (embed p) = Loop.emit st ns k p := by
  have all (es : List Event) : es.all unrestricted.event = true := by
    apply List.all_eq_true.mpr
    intro e _
    cases e <;> rfl
  have args (site : Direct.Site) : unrestricted.args site = true := by
    simp [Access.args,unrestricted]
  have permit (ops : List Instr) : ops.all unrestricted.permit = true := by simp [unrestricted]
  induction p generalizing α st ns with
  | leave => rfl
  | step es rest ih => simp [embed,emit,Loop.emit,all,guard,ih]
  | direct site rest ih => simp [embed,emit,Loop.emit,all,args,permit,guard,ih]
  | scope l r ih jh => simp only [embed,emit,Loop.emit,ih,jh]
  | branch x l r ih jh | loop x l r ih jh =>
    simp only [embed,emit,Loop.emit,ih,jh]
    simp [unrestricted]

theorem compatible (p : Loop.Body) : lower host hs (embed p) = Control.compile host hs p := by
  simp only [lower,Control.compile,emit_embed]

theorem accepts_core (pass : lower host hs body = some piece) :
    ∃ tree, E.check host (.part (.core piece.code.resources)) = some (tree,piece.plan) :=
  L1.checked_core (checked pass)

-- 词法语句在顶层没有额外的实参限制。外层形式通过一次普通返回闭合。
theorem unrestricted_stmt (s : Stmt) : unrestricted.inspect (L1.layout s) = true := by
  have drop (x : Name) (k : Option Key) : unrestricted.inspect (L1.dropPlan x k) = true := by
    cases k <;> simp [L1.dropPlan,Access.inspect,unrestricted]
  induction s <;> simp_all [L1.layout,Access.inspect,unrestricted]

def discard : Cases Handler := ⟨⟨.plain,.skip⟩,⟨.plain,.skip⟩⟩

theorem lexical_iff (s : Stmt) :
    (lower host discard (.lexical s (.leave (.ret .ok .plain)))).isSome = true ↔
      L1.accepts host s = true := by
  unfold lower
  rw [emit,unrestricted_stmt,Bool.and_true]
  change _ ↔ L1.valid ({} : State).env ({} : State).table.live host s = true
  split
  · rename_i valid
    exact ⟨fun _ => valid,fun _ => by rfl⟩
  · rename_i bad
    simp [bad]

-- 转交只读参数时逐层检查。一个只读名字即使完全没有被内层函数使用，
-- 也不能在下一次调用时升级为所有者。
theorem forwarded {parent : Callee.SiteF Body} {entry : State} {sig : Signature}
    {inner yes no : Body} {x : Name} {s : Slot}
    (pass : emit host (inside entry parent) st ns k (.call sig inner yes no) = some edges)
    (kept : Direct.keep entry parent.args x = some s) :
    x ∉ leaves sig.owned ∧ (x ∈ sig.shared → x ∈ parent.shared) := by
  simp only [emit] at pass
  split at pass
  case isFalse => contradiction
  rename_i ready
  obtain ⟨owned,shared⟩ := Bool.and_eq_true_iff.mp ready.2
  constructor
  · intro mem
    have permit := List.all_eq_true.mp owned x mem
    simp [inside,kept] at permit
  · intro mem
    have permit := List.all_eq_true.mp shared x mem
    simpa [inside,Callee.access,StackCall.access,Call.allowed,Call.names,
      SharedCall.accepts,kept] using permit

-- 同一个调用点可任意次进入。预算用尽时只得到递归前缀，不能执行后段。
theorem recursive_prefix {site : UnifiedRec.Site} {rest : Body}
    (ctx : Context st ns f)
    (pass : emit host a st ns k (.recursive site rest) = some edges) (bits : List Bool) :
    ∃ last es, site.observe bits = some (last,es) ∧ RecGroup.Valid site.args last ∧
      f.advance (es.map Event.instr) = some f ∧
      (∀ e ∈ es, a.event e = true) ∧
      ∀ i piece, edges i = some piece →
        if last.isEmpty then
          ∃ tail : Piece, piece = site.summary.seq tail ∧
            ∀ ys ks full, Trace tail.code tail.plan ys ks full →
              Trace piece.code piece.plan (es.map Event.instr ++ ys) ks full
        else Trace piece.code piece.plan (es.map Event.instr) [] false := by
  rw [emit] at pass
  split at pass
  case isFalse => contradiction
  rename_i valid
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp pass
  cases eq
  obtain ⟨last,es,ran,frames,trace,step⟩ := UnifiedRec.prefix_safe ctx valid.1 bits
  refine ⟨last,es,ran,frames,step,?_,?_⟩
  · intro e mem
    exact List.all_eq_true.mp valid.2.2 e (UnifiedRec.in_events ran mem)
  · intro i piece hit
    obtain ⟨tail,_,eq⟩ := Option.map_eq_some_iff.mp hit
    subst piece
    cases last with
    | nil => exact ⟨tail,rfl,fun _ _ _ more => Trace.next trace more⟩
    | cons => exact .first trace

end SHITalgebra.L1.Unified
