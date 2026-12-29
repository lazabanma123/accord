import SHITalgebra.Core.Data.Aggregate
import SHITalgebra.Derived.Base.Untagged

/-! Result 的两种出口。每个构造器有固定的资源布局，标签随值产生。
静态检查两臂。运行时只用原标签分派，不再读取所有者表或分配历史。 -/
namespace SHITalgebra.Owner.Dispatch
open Creation Aggregate

inductive Tag where
  | ok
  | err
  deriving DecidableEq, Repr

structure Cases (α : Type) where
  ok : α
  err : α

def Cases.get (c : Cases α) : Tag → α
  | .ok => c.ok
  | .err => c.err

structure Arm where
  body : List Event
  payload : Value

-- 对载荷的整体解构和移交。显式忽略一个分支也是处理了该分支。
structure Handler where
  pat : Pattern := .ignore
  fields : Bundle.Fields := []

inductive Use where
  | ignore
  | unpack (handlers : Cases (Option Handler))

def Use.get : Use → Tag → Option Handler
  | .ignore, _ => some {}
  | .unpack handlers, tag => handlers.get tag

def Tag.index : Tag → Nat
  | .ok => 0
  | .err => 1

structure Code where
  build : List Op
  exit : List Op

-- 只输出构造代码和相应的出口代码。入口状态、布局和可见名留在检查器里。
def emit (st : State) (a : Arm) (tag : Tag) (use : Use) : Option Code := do
  let handler ← use.get tag
  let mid ← scan st a.body
  let (_, head) ← lower st.env (a.body.map Event.instr)
  let (_, tail) ← close mid (bindings (a.body.map Event.instr)) (.variant tag.index a.payload)
    (.variant tag.index handler.pat) handler.fields
  return ⟨head, tail⟩

def compile (st : State) (src : Cases Arm) (use : Use) : Option (Cases Code) := do
  let left ← emit st src.ok .ok use
  let right ← emit st src.err .err use
  return ⟨left, right⟩

-- condition 只在构造时使用。交给消费端的唯一判别信息是构造器自身的 tag。
def chosen (condition : Bool) : Tag := if condition then .ok else .err

def produce (code : Cases Code) (condition : Bool) (h : Heap) : Option (Tag × Heap) := do
  let tag := chosen condition
  let before ← execute Heap.step h (code.get tag).build
  return (tag, before)

def consume (code : Cases Code) (result : Tag × Heap) : Option Heap :=
  execute Heap.step result.2 (code.get result.1).exit

def producePlain (code : Cases Code) (condition : Bool) (h : Untagged.State) :
    Tag × Untagged.State :=
  let tag := chosen condition
  (tag, (code.get tag).build.foldl Untagged.step h)

def consumePlain (code : Cases Code) (result : Tag × Untagged.State) : Untagged.State :=
  (code.get result.1).exit.foldl Untagged.step result.2

variable {st : State} {src : Cases Arm} {use : Use} {code : Cases Code} {h : Heap}

theorem both_checked (pass : compile st src use = some code) (tag : Tag) :
    emit st (src.get tag) tag use = some (code.get tag) := by
  obtain ⟨_, left, rest⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_, right, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  cases tag
  · exact left
  · exact right

theorem missing {tag : Tag} (absent : use.get tag = none) :
    compile st src use = none := by
  cases pass : compile st src use with
  | none => rfl
  | some c =>
    have impossible := both_checked pass tag
    simp [emit, absent] at impossible

-- 把运行时选中的构造路径和对应出口接回单个已验证的聚合值。
theorem selected (pass : compile st src use = some code) (tag : Tag) :
    let a := src.get tag
    let c := code.get tag
    ∃ handler mid next, use.get tag = some handler ∧ scan st a.body = some mid ∧
      (∃ e, lower st.env (a.body.map Event.instr) = some (e, c.build)) ∧
      close mid (bindings (a.body.map Event.instr)) (.variant tag.index a.payload)
        (.variant tag.index handler.pat) handler.fields = some (next, c.exit) ∧
      Aggregate.compile st a.body (.variant tag.index a.payload)
        (.variant tag.index handler.pat) handler.fields = some (next, c.build ++ c.exit) := by
  obtain ⟨handler, branch, rest⟩ := Option.bind_eq_some_iff.mp (both_checked pass tag)
  obtain ⟨mid, scanned, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨e, head⟩, lo, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨next, tail⟩, done, eq⟩ := Option.bind_eq_some_iff.mp rest
  have same : code.get tag = ⟨head, tail⟩ := (Option.some.inj eq).symm
  dsimp only
  rw [same]
  exact ⟨handler, mid, next, branch, scanned, ⟨e, lo⟩, done,
    by simp [Aggregate.compile, scanned, lo, done]⟩

-- before 是本次构造实际得到的堆，出口不得另选分支或重新执行构造。
theorem dispatch_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : compile st src use = some code) (condition : Bool) :
    let tag := chosen condition
    let a := src.get tag
    ∃ handler mid before next k, use.get tag = some handler ∧
      scan st a.body = some mid ∧ produce code condition h = some (tag, before) ∧
      consume code (tag, before) = some k ∧
      consumePlain code (tag, Untagged.strip before) = Untagged.strip k ∧
      OK next ∧ project k = next.table ∧ NoFuture k ∧
      Discharged (.variant tag.index a.payload) handler.fields mid before k ∧
      (∀ x y, (x,y) ∈ handler.fields → Bundle.Returned mid.history.links mid.env before next.env k x y) ∧
      ∀ part, part <+: (code.get tag).exit → ∃ b,
        execute Heap.step before part = some b ∧ Bundle.Valid mid.history.links (project b) ∧
        NoFuture b := by
  let tag := chosen condition
  obtain ⟨handler, mid, next, branch, scanned, ⟨e, lo⟩, done, _⟩ := selected pass tag
  obtain ⟨good, typed⟩ := scan_sound ok scanned
  have owns := ok.owns
  rw [← proj] at typed owns
  obtain ⟨_, before, ran, same, safe⟩ := Owner.sound wf owns typed
  cases exec : execute Heap.step h (code.get tag).build <;> simp [evalWith, lo, exec] at ran
  obtain ⟨rfl, rfl⟩ := ran
  obtain ⟨ready, _, k, after, final, valid, gone, returned⟩ :=
    close_sound good safe same done
  refine ⟨handler, mid, _, next, k, branch, scanned, ?_, after, Untagged.run_eq after,
    ready, final, valid, gone, returned, fun _ pre => Aggregate.prefix_sound good safe same done pre⟩
  simp [produce, tag] at exec ⊢
  simp [exec]

-- 完整忽略：任意运行期选择都能执行，空入口下最终没有活槽。
theorem ignored (pass : compile {} src .ignore = some code) (condition : Bool) :
    ∃ k, (produce code condition {} >>= consume code) = some k ∧ ∀ s, k.data s = none := by
  obtain ⟨handler, _, _, branch, _, _, _, ran⟩ := selected pass (chosen condition)
  have deflt : handler = {} := (Option.some.inj branch).symm
  subst handler
  obtain ⟨k, exec, empty⟩ := Aggregate.closed_empty ran
  unfold SHITalgebra.run at exec
  rw [execute_append] at exec
  obtain ⟨before, init, exit⟩ := Option.bind_eq_some_iff.mp exec
  exact ⟨k, by simp [produce, consume, init, exit], empty⟩

-- 擦除后也只传递原有的标签和去掉世代的堆。
theorem erase_sound (ok : OK st) (wf : NoFuture h) (proj : project h = st.table)
    (pass : compile st src use = some code) (condition : Bool) :
    ∃ k, (produce code condition h >>= consume code) = some k ∧
      consumePlain code (producePlain code condition (Untagged.strip h)) = Untagged.strip k := by
  obtain ⟨_, _, before, _, k, _, _, init, exit, plain, _⟩ :=
    dispatch_sound ok wf proj pass condition
  refine ⟨k, by rw [init]; exact exit, ?_⟩
  obtain ⟨_, head, eq⟩ := Option.bind_eq_some_iff.mp init
  have same := (Prod.mk.inj (Option.some.inj eq)).2
  simp only [producePlain, Untagged.run_eq head, same]
  exact plain

end SHITalgebra.Owner.Dispatch
