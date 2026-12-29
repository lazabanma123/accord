import SHITalgebra.Derived.Data.Dispatch
import SHITalgebra.Derived.Storage.ExportDeps

/-! Result 的成功载荷是二选一的枚举。每个构造器有一份已解析的资源布局。
消费端只得到原有的两层标签和堆，错误值不携带内层标签。 -/
namespace SHITalgebra.Owner.NestedResult
open Creation Aggregate Dispatch

inductive Inner where
  | owned | external
  deriving DecidableEq, Repr

inductive Tag where
  | ok (kind : Inner)
  | err
  deriving DecidableEq, Repr

def Inner.index : Inner → Nat
  | .owned => 0
  | .external => 1

structure Branches (α : Type) where
  owned : α
  external : α
  err : α

def Branches.get (bs : Branches α) : Tag → α
  | .ok .owned => bs.owned
  | .ok .external => bs.external
  | .err => bs.err

def Branches.path (bs : Branches α) (i : Inner) : Cases α := ⟨bs.get (.ok i), bs.err⟩

-- 包装内层标签，外层标签继续由 Dispatch.emit 处理。
def arms (src : Branches Arm) (i : Inner) : Cases Arm :=
  let a := src.get (.ok i)
  ⟨{a with payload := .variant i.index a.payload}, src.err⟩

inductive Policy where
  | ignore
  | unpack (handlers : Branches (Option Handler))

def Policy.path (u : Policy) (i : Inner) : Use :=
  match u with
  | .ignore => .ignore
  | .unpack hs =>
    .unpack ⟨(hs.get (.ok i)).map fun h => {h with pat := .variant i.index h.pat}, hs.err⟩

def compile (st : State) (src : Branches Arm) (u : Policy) : Option (Branches Code) := do
  let left ← emit st (arms src .owned).ok .ok (u.path .owned)
  let right ← emit st (arms src .external).ok .ok (u.path .external)
  let err ← emit st src.err .err (u.path .owned)
  return ⟨left, right, err⟩

variable {st : State} {src : Branches Arm} {u : Policy} {code : Branches Code} {h : Heap}

theorem checked (pass : compile st src u = some code) (i : Inner) :
    Dispatch.compile st (arms src i) (u.path i) = some (code.path i) := by
  obtain ⟨_, left, rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_, right, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, err, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have same : emit st (arms src i).err .err (u.path i) =
      emit st src.err .err (u.path .owned) := by cases u <;> rfl
  rw [Dispatch.compile, same]
  cases i <;> simp only [left, right, err] <;> rfl

theorem missing {hs : Branches (Option Handler)} {tag : Tag} (absent : hs.get tag = none) :
    compile st src (.unpack hs) = none := by
  cases pass : compile st src (.unpack hs) with
  | none => rfl
  | some plan =>
    cases tag with
    | ok i =>
      have miss : ((Policy.unpack hs).path i).get .ok = none := by simp [Policy.path, Use.get, Cases.get, absent]
      have bad := checked pass i
      rw [Dispatch.missing miss] at bad
      contradiction
    | err =>
      have miss : ((Policy.unpack hs).path .owned).get .err = none := by exact absent
      have bad := checked pass .owned
      rw [Dispatch.missing miss] at bad
      contradiction

def choose (i : Inner) (success : Bool) : Tag := if success then .ok i else .err

def exits (plan : Branches Code) : Branches (List Op) :=
  ⟨plan.owned.exit, plan.external.exit, plan.err.exit⟩

def produce (plan : Branches Code) (i : Inner) (success : Bool) (heap : Heap) :
    Option (Tag × Heap) := do
  let tag := choose i success
  let before ← execute Heap.step heap (plan.get tag).build
  return (tag, before)

def consume (out : Branches (List Op)) (value : Tag × Heap) :=
  execute Heap.step value.2 (out.get value.1)

def producePlain (plan : Branches Code) (i : Inner) (success : Bool) (heap : Untagged.State) :=
  let tag := choose i success
  (tag, (plan.get tag).build.foldl Untagged.step heap)

def consumePlain (out : Branches (List Op)) (value : Tag × Untagged.State) :=
  (out.get value.1).foldl Untagged.step value.2

theorem selected_code (plan : Branches Code) (i : Inner) (success : Bool) :
    plan.get (choose i success) = (plan.path i).get (chosen success) ∧
    (exits plan).get (choose i success) = ((plan.path i).get (chosen success)).exit := by
  cases success <;> cases i <;> exact ⟨rfl, rfl⟩

-- 整体丢弃与逐臂解构共用同一个分派证明。出口对构造得到的堆执行。
theorem sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : compile st src u = some code) (i : Inner) (success : Bool) :
    let t := chosen success
    let a := (arms src i).get t
    ∃ handler mid before next k, (u.path i).get t = some handler ∧
      scan st a.body = some mid ∧
      produce code i success h = some (choose i success, before) ∧
      consume (exits code) (choose i success, before) = some k ∧
      OK next ∧ project k = next.table ∧ NoFuture k ∧
      Discharged (.variant t.index a.payload) handler.fields mid before k ∧
      (∀ x y, (x,y) ∈ handler.fields → Bundle.Returned mid.history.links mid.env before next.env k x y) ∧
      ∀ part, part <+: (exits code).get (choose i success) → ∃ b,
        execute Heap.step before part = some b ∧ Bundle.Valid mid.history.links (project b) ∧
        NoFuture b := by
  obtain ⟨handler, mid, before, next, k, branch, scanned, init, done, _, good, same, safe,
    gone, returned, every⟩ := dispatch_sound ok wf proj (checked pass i) success
  obtain ⟨build, exit⟩ := selected_code code i success
  refine ⟨handler, mid, before, next, k, branch, scanned, ?_, ?_, good, same, safe, gone,
    returned, ?_⟩
  · obtain ⟨_, first, eq⟩ := Option.bind_eq_some_iff.mp init
    cases eq
    simp [produce, build, first]
  · rw [consume, exit]
    exact done
  · rwa [exit]

-- 在每一臂上直接核对显式交接。若私有分配器被解构后丢弃，就不能单独返回子槽。
theorem explicit_deps (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : compile st src u = some code) (i : Inner) (t : Dispatch.Tag) :
    let a := (arms src i).get t
    ∃ handler mid next, (u.path i).get t = some handler ∧ scan st a.body = some mid ∧
      Aggregate.close mid (bindings (a.body.map Event.instr)) (.variant t.index a.payload)
        (.variant t.index handler.pat) handler.fields = some (next, ((code.path i).get t).exit) ∧
      (∀ z ∈ ExportDeps.select mid (.variant t.index a.payload) (handler.fields.map Prod.fst),
        z ∈ handler.fields.map Prod.fst) ∧
      ∀ c p, (c,p) ∈ next.history.links ↔
        (c,p) ∈ mid.history.links ∧ next.table.live c = true := by
  obtain ⟨handler, mid, next, branch, scanned, _, done, _⟩ := selected (checked pass i) t
  obtain ⟨good, typed⟩ := scan_sound ok scanned
  have owns := ok.owns
  rw [← proj] at typed owns
  obtain ⟨_, _, _, same, safe⟩ := Owner.sound wf owns typed
  refine ⟨handler, mid, next, branch, scanned, done, ?_, ?_⟩
  · exact ExportDeps.necessary good safe same
      (roots := handler.fields.map Prod.fst) (fun _ mem => mem) done
  · exact fun _ _ => finish_edges (Aggregate.checked done).2.2

-- 擦除所有者表和世代之后，只按枚举标签执行相应的清理序列。
theorem erased (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : compile st src u = some code) (i : Inner) (success : Bool) :
    ∃ k, (produce code i success h >>= consume (exits code)) = some k ∧
      consumePlain (exits code) (producePlain code i success (Untagged.strip h)) =
        Untagged.strip k := by
  obtain ⟨_, _, before, _, k, _, _, init, done, _⟩ := sound ok wf proj pass i success
  refine ⟨k, by rw [init]; exact done, ?_⟩
  obtain ⟨_, build, eq⟩ := Option.bind_eq_some_iff.mp init
  cases eq
  unfold producePlain consumePlain
  dsimp only
  rw [Untagged.run_eq build]
  exact Untagged.run_eq done

-- 外层可以非空。整体丢弃后，活槽只能来自入口，不能残留本次新建的载荷。
theorem ignored (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : compile st src .ignore = some code) (i : Inner) (success : Bool) :
    ∃ k, (produce code i success h >>= consume (exits code)) = some k ∧
      ∀ s, k.data s ≠ none → h.data s ≠ none := by
  obtain ⟨handler, _, next, branch, _, _, _, compiled⟩ :=
    selected (checked pass i) (chosen success)
  have deflt : handler = {} := (Option.some.inj branch).symm
  subst handler
  obtain ⟨good, prior, k, ran, same, _⟩ := Creation.compile_sound ok wf proj
    (Aggregate.erase compiled)
  refine ⟨k, ?_, ?_⟩
  · rw [execute_append] at ran
    obtain ⟨_, init, exit⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨build, done⟩ := selected_code code i success
    simp [produce, consume, build, done, init, exit]
  · intro s live
    have present : next.table.live s = true := by
      rw [← same]
      obtain ⟨_, found⟩ := Option.ne_none_iff_exists'.mp live
      simp [project, found]
    obtain ⟨x, bound⟩ := (good.owns.cover s).mp present
    have start := (prior x s bound).resolve_left (by simp)
    have alive := (ok.owns.cover s).mpr ⟨x, start⟩
    rw [← proj] at alive
    intro absent
    simp [project, absent] at alive

end SHITalgebra.Owner.NestedResult
