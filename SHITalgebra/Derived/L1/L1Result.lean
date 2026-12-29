import SHITalgebra.Derived.L1.L1
import SHITalgebra.Derived.Data.Dispatch

/-! 单个局部整槽的 Result 返回。Ok 移交原实例，Err 仅携带普通值。
    调用者的处理按返回标签接到各自出口，处理结束后才合并所有者表。 -/
namespace SHITalgebra.L1.Result
open Owner E
open Owner.Dispatch (Tag Cases)
open E.Capability (Key Code Trace)

-- 已解析的控制流。返回是终点，提前返回的另一臂可以继续执行。
inductive Tail where
  | ret (tag : Tag)
  | step (p : Stmt) (rest : Tail)
  | branch (test : Name) (left right : Tail)

structure Call where
  src : Name
  dst : Name
  slot : Slot
  initial : Nat
  onDrop : Option Key
  handlers : Cases Stmt

def Tail.valid (e : Env) (busy : Slot → Bool) (host : List Key) : Tail → Bool
  | .ret _ => true
  | .step p r => L1.valid e busy host p && r.valid e busy host
  | .branch x a b => (e x).isSome && a.valid e busy host && b.valid e busy host

-- 两个调用者分支分别检查。Err 处理器看不到任何返回的资源。
def acceptsFrom (e : Env) (busy : Slot → Bool) (host : List Key) (c : Call) (p : Tail) :=
  c.src != c.dst && (e c.src).isNone && (e c.dst).isNone && !busy c.slot &&
  c.onDrop.toList.all (host.contains ·) &&
  p.valid (put e c.src (some c.slot)) (put busy c.slot true) host &&
  valid (put e c.dst (some c.slot)) (put busy c.slot true) host c.handlers.ok &&
  valid e busy host c.handlers.err

def accepts := acceptsFrom empty (fun _ => false)

def exitCode (c : Call) : Tag → Code
  | .ok => .seq (.resource (.block [.move c.src c.dst]))
      (.seq (lower c.handlers.ok) (release c.dst c.onDrop))
  | .err => .seq (release c.src c.onDrop) (lower c.handlers.err)

def emit (c : Call) : Tail → Code
  | .ret t => exitCode c t
  | .step p r => .seq (lower p) (emit c r)
  | .branch x a b => .seq (lower (.read x)) (.branch (emit c a) (emit c b))

def compile (c : Call) (p : Tail) : Code :=
  .seq (.resource (.block [.create c.src c.slot c.initial])) (emit c p)

private def exitPlan (c : Call) : Tag → Plan
  | .ok => .seq (.block [.move c.src c.dst])
      (.seq (layout c.handlers.ok) (dropPlan c.dst c.onDrop))
  | .err => .seq (dropPlan c.src c.onDrop) (layout c.handlers.err)

def plan (c : Call) : Tail → Plan
  | .ret t => exitPlan c t
  | .step p r => .seq (layout p) (plan c r)
  | .branch x a b => .seq (.block [.read x]) (.branch (plan c a) (plan c b))

def layoutOf (c : Call) (p : Tail) : Plan :=
  .seq (.block [.create c.src c.slot c.initial]) (plan c p)

variable {f g m : State} {host : List Key} {c : Call} {p : Tail}
  {a b : Code} {l r : Plan}

-- 带非空入口和出口的局部检查，支持在合并前改变所有者表。
structure Checked (host : List Key) (f g : State) (a : Code) (l : Plan) : Prop where
  resource : build f a.resources = some (g,l)
  grants : ∀ k ∈ a.needs, k ∈ host

theorem Checked.seq (u : Checked host f m a l) (v : Checked host m g b r) :
    Checked host f g (.seq a b) (.seq l r) where
  resource := by simp [Code.resources,build,u.resource,v.resource]
  grants k h := (List.mem_append.mp h).elim (u.grants k) (v.grants k)

theorem Checked.branch (u : Checked host f g a l) (v : Checked host f g b r) :
    Checked host f g (.branch a b) (.branch l r) where
  resource := by simp [Code.resources,build,u.resource,v.resource,same]
  grants k h := (List.mem_append.mp h).elim (u.grants k) (v.grants k)

private theorem stmt {s : Stmt} (ok : valid f.env f.table.live host s = true) :
    Checked host f f (lower s) (layout s) := ⟨balanced ok, authorized ok⟩

private theorem block {i : Instr} (ok : f.advance [i] = some g) :
    Checked host f g (.resource (.block [i])) (.block [i]) :=
  ⟨by simp [Code.resources,build,ok],by simp [Code.needs]⟩

private theorem drop {x : Name} {key : Option Key} (free : f.advance [.free x] = some g)
    (cap : key.toList.all (host.contains ·) = true) :
    Checked host f g (release x key) (dropPlan x key) := by
  cases key with
  | none => exact block free
  | some k =>
    have noop : f.advance [] = some f := Frame.advance_iff.mpr rfl
    have req : Checked host f f (.request k) (.block []) :=
      ⟨by simp [Code.resources,build,noop],by simpa [Code.needs] using cap⟩
    exact req.seq (block free)

private theorem tail_checked
    (ok : p.valid g.env g.table.live host = true)
    (exit : ∀ tag, Checked host g f (exitCode c tag) (exitPlan c tag)) :
    Checked host g f (emit c p) (plan c p) := by
  induction p with
  | ret t => exact exit t
  | step s rest ih =>
    simp only [Tail.valid,Bool.and_eq_true] at ok
    exact (stmt ok.1).seq (ih ok.2)
  | branch x a b ih jh =>
    simp only [Tail.valid,Bool.and_eq_true] at ok
    exact (stmt (s := .read x) ok.1.1).seq ((ih ok.1.2).branch (jh ok.2))

-- 用同一入口描述两种绑定。证明中按 dst 构造的帧只表示交接后的表形状，
-- 实际生成的 Ok 指令只有一次 Move，既不创建第二个槽，也不移回。
theorem balanced (ok : acceptsFrom f.env f.table.live host c p = true) :
    Checked host f f (compile c p) (layoutOf c p) := by
  simp only [acceptsFrom,Bool.and_eq_true,bne_iff_ne,Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ne,src⟩,dst⟩,vacant⟩,cap⟩,body⟩,yes⟩,no⟩ := ok
  obtain ⟨localF,entry,names,live,free⟩ := scope_steps src vacant c.initial
  obtain ⟨retF,_,out,alive,dropRet⟩ := scope_steps dst vacant c.initial
  have move : localF.advance [.move c.src c.dst] = some retF := by
    have bound : localF.env c.src = some c.slot := by simp [names,put]
    have fresh : localF.env c.dst = none := by simp [names,put,Ne.symm ne,dst]
    let next : State := ⟨_,_,localF.owns.transfer c.src c.dst,localF.covers⟩
    have eq : next = retF := by
      apply Frame.same_frame _ (by simp)
      funext z
      by_cases hs : z = c.src
      · simp [next,transfer,swap,hs,ne,fresh,out,put,src]
      by_cases hd : z = c.dst
      · simp [next,transfer,swap,hd,Ne.symm ne,bound,out,put]
      simp [next,transfer,swap,hs,hd,out,names,put]
    rw [← eq]
    exact Frame.advance_iff.mpr (move_unchanged _ _ bound fresh)
  refine (block entry).seq (tail_checked (by rw [names,live]; exact body) ?_)
  intro tag
  cases tag with
  | ok =>
    have use := stmt (f := retF) (host := host) (s := c.handlers.ok)
      (by rw [out,alive]; exact yes)
    exact (block move).seq (use.seq (drop dropRet cap))
  | err => exact (drop free cap).seq (stmt no)

theorem checked (ok : accepts host c p = true) :
    Capability.check host (compile c p) = some (layoutOf c p) := by
  have pass := balanced (f := Frame.start) ok
  exact Capability.checked.mpr ⟨E.Program.check_iff.mpr pass.resource,pass.grants⟩

-- 到达 return 为止的源层事件。实际选中的标签同时决定交接和调用者分支。
inductive Reaches : Tail → Tag → List Instr → List Key → Prop where
  | ret : Reaches (.ret tag) tag [] []
  | step : Run s xs ks → Reaches rest tag ys js →
      Reaches (.step s rest) tag (xs ++ ys) (ks ++ js)
  | left : Reaches yes tag xs ks → Reaches (.branch x yes no) tag (.read x :: xs) ks
  | right : Reaches no tag xs ks → Reaches (.branch x yes no) tag (.read x :: xs) ks

variable {xs ys zs : List Instr} {ks js : List Key} {tag : Tag}

private theorem stmt_frame {s : Stmt} (ok : valid g.env g.table.live host s = true)
    (run : Run s xs ks) : g.advance xs = some g := by
  obtain ⟨_,step,eq⟩ := (E.verified (L1.balanced ok)).2 (L1.coverage run).observe
  exact eq rfl ▸ step

theorem before_return (ok : p.valid g.env g.table.live host = true)
    (hit : Reaches p tag xs ks) : g.advance xs = some g := by
  induction hit with
  | ret => exact Frame.advance_iff.mpr rfl
  | step run _ ih =>
    simp only [Tail.valid,Bool.and_eq_true] at ok
    exact Target.cat (stmt_frame ok.1 run) (ih ok.2)
  | left _ ih =>
    simp only [Tail.valid,Bool.and_eq_true] at ok
    exact Target.cat (stmt_frame (host := host) (s := .read _) ok.1.1 .read) (ih ok.1.2)
  | right _ ih =>
    simp only [Tail.valid,Bool.and_eq_true] at ok
    exact Target.cat (stmt_frame (host := host) (s := .read _) ok.1.1 .read) (ih ok.2)

def handoff (c : Call) : Tag → Instr
  | .ok => .move c.src c.dst
  | .err => .free c.src

def before (c : Call) (xs : List Instr) := .create c.src c.slot c.initial :: xs

-- 直接观察调用者尚未运行的边界，避免仅凭程序最终清空误判交接正确。
theorem at_return (ok : accepts host c p = true) (hit : Reaches p tag xs ks) :
    ∃ e h v out final,
      Owner.run (before c xs) = some (e,h) ∧ e c.src = some c.slot ∧
      h.data c.slot = some v ∧
      Owner.run (before c xs ++ [handoff c tag]) = some (out,final) ∧ out c.src = none ∧
      match tag with
      | .ok => out c.dst = some c.slot ∧ final = h
      | .err => out c.dst = none ∧ final.data c.slot = none ∧
        final.epoch c.slot = h.epoch c.slot + 1 := by
  unfold accepts at ok
  simp only [acceptsFrom,Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ne,_⟩,_⟩,_⟩,_⟩,tail⟩,_⟩,_⟩ := ok
  obtain ⟨g,entry,names,live,_⟩ := scope_steps (f := Frame.start)
    (x := c.src) (s := c.slot) rfl rfl c.initial
  have body : p.valid g.env g.table.live host = true := by
    rw [names,live]; exact tail
  have steps := Target.cat entry (before_return body hit)
  have wf : NoFuture {} := by intro a s gen found; cases found
  obtain ⟨_,h,ran,proj,_⟩ := Owner.sound wf empty_ok (Frame.advance_iff.mp steps)
  have bound : g.env c.src = some c.slot := by simp [names,put]
  have fresh : g.env c.dst = none := by simp [names,put,Ne.symm ne,Frame.start,empty]
  have alive := (g.owns.cover c.slot).mpr ⟨_,bound⟩
  rw [← proj] at alive
  obtain ⟨v,data⟩ := Option.isSome_iff_exists.mp (show (h.data c.slot).isSome = true from alive)
  have start : Owner.run (before c xs) = some (g.env,h) := ran
  refine ⟨g.env,h,v,?_⟩
  cases tag with
  | ok =>
    obtain ⟨_,_,gone,kept,_⟩ := move_spec g.owns bound fresh
    refine ⟨transfer g.env c.src c.dst,h,start,bound,data,?_,gone,kept,rfl⟩
    unfold Owner.run at start ⊢
    rw [eval_append,start,Option.bind_some]
    exact move_unchanged _ _ bound fresh
  | err =>
    refine ⟨put g.env c.src none,h.applyAt c.slot v .free,start,bound,data,?_,?_⟩
    · unfold Owner.run at start ⊢
      rw [eval_append,start,Option.bind_some]
      simp [handoff,evalWith,Owner.lower,resolve,bound,execute,Heap.step,Heap.lookup,data]
    · simp [Heap.applyAt,put,Ne.symm ne,fresh]

-- 两列事件都按交接顺序拼接。Err 的销毁能力先于错误处理，Ok 则在使用后请求。
def suffixOps (c : Call) (ys : List Instr) : Tag → List Instr
  | .ok => .move c.src c.dst :: (ys ++ [.free c.dst])
  | .err => .free c.src :: ys

def suffixKeys (c : Call) (js : List Key) : Tag → List Key
  | .ok => js ++ c.onDrop.toList
  | .err => c.onDrop.toList ++ js

private theorem exit_trace (use : Run (c.handlers.get tag) ys js) :
    Trace (exitCode c tag) (exitPlan c tag) (suffixOps c ys tag) (suffixKeys c js tag) true := by
  cases tag with
  | ok => exact .next (.resource .done) (.next (L1.coverage use) (drop_trace _ _))
  | err => exact .next (drop_trace _ _) (L1.coverage use)

private theorem tail_trace (hit : Reaches p tag xs ks) (use : Run (c.handlers.get tag) ys js) :
    Trace (emit c p) (plan c p) (xs ++ suffixOps c ys tag) (ks ++ suffixKeys c js tag) true := by
  induction hit with
  | ret => exact exit_trace use
  | step run _ ih =>
    simpa only [emit,plan,List.append_assoc] using Trace.next (L1.coverage run) (ih use)
  | left _ ih => exact Trace.next (xs := [.read _]) (ks := []) (L1.coverage .read) (.left (ih use))
  | right _ ih => exact Trace.next (xs := [.read _]) (ks := []) (L1.coverage .read) (.right (ih use))

theorem coverage (hit : Reaches p tag xs ks) (use : Run (c.handlers.get tag) ys js) :
    Trace (compile c p) (layoutOf c p) (before c xs ++ suffixOps c ys tag)
      (ks ++ suffixKeys c js tag) true :=
  Trace.next (xs := [.create c.src c.slot c.initial]) (ks := []) (.resource .done) (tail_trace hit use)

theorem closed (ok : accepts host c p = true) (hit : Reaches p tag xs ks)
    (use : Run (c.handlers.get tag) ys js) :
    (∀ k ∈ ks ++ suffixKeys c js tag, k ∈ host) ∧
    Owner.ClosedRun (before c xs ++ suffixOps c ys tag) :=
  Capability.closed (checked ok) (coverage hit use)

end SHITalgebra.L1.Result
