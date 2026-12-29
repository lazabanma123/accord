import SHITalgebra.Derived.L1.L1Unwind
import SHITalgebra.Core.E.DepViews

/-! 一个词法窗口借用当前名字指向的块。布局来自本次操作的输入，
    所有者与活槽清单只能来自当前上下文。 -/
namespace SHITalgebra.L1.UnifiedViews
open Owner
open Storage
open E.Dep E.Dep.Flow
open Unwind (Context Piece cursor)

structure Site where
  layout : Views.Layout
  window : Views.Window

structure Plan where
  slot : Slot
  events : List Split.Event
  last : Storage.State

def storage (st : Creation.State) (p : Site) : Storage.State :=
  ⟨st.table,st.history.created,p.layout.block,p.layout.memory⟩

def reads (e : Split.Event) : Bool := e.action == .read

-- 共享实参只允许生成读事件。切片的名字只在 SplitPins.check 内有效。
def lower (st : Creation.State) (read write : Bool) (p : Site) : Option Plan := do
  let w := p.window
  let s ← st.env w.root
  let mem := storage st p
  guard (read && checkAll mem && Independent.separated mem)
  let (events,last) ← SplitPins.check (ViewPins.start (LoanPins.start st.env)) mem
    w.root w.parts w.body (Protection.batch (Views.changes w.updates))
  guard (write || events.all reads)
  return ⟨s,events,last⟩

def Plan.piece (q : Plan) : Piece :=
  let live := q.last.slots.map fun s => (s,q.last.block s)
  { Piece.block [] with bytes := .window q.slot (q.last.block q.slot) q.events live }

variable {st : Creation.State} {ns : List Name} {f : E.State}
  {read write : Bool} {p : Site} {q : Plan}

theorem checked (ctx : Context st ns f) (pass : lower st read write p = some q) :
    read = true ∧ (write = false → ∀ e ∈ q.events, e.action = .read) ∧
    st.env p.window.root = some q.slot ∧
    Views.Ready (cursor st f) (storage st p) ∧
    Views.window (cursor st f) (storage st p) p.window = some (q.events,q.last) ∧
    Views.Ready (cursor st f) q.last ∧ q.last.block = p.layout.block ∧
    q.last.slots = st.history.created ∧ q.last.table = st.table := by
  obtain ⟨s,root,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,gate,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨es,last⟩,ran,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,allowed,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have cover : Covers (storage st p) := ctx.good.recorded.cover
  simp [guard] at gate
  obtain ⟨r,v,sep⟩ := gate
  have ready : Views.Ready (cursor st f) (storage st p) :=
    ⟨ctx.table.symm,cover,(checkAll_iff cover).mp v,(Independent.separated_iff cover).mp sep⟩
  have one : Views.window (cursor st f) (storage st p) p.window = some (es,last) := by
    unfold Views.window Views.frame
    simp only [cursor]
    rw [ctx.env]
    exact ran
  obtain ⟨after,blocks,slots,_⟩ := Views.resumed ready one
  refine ⟨r,?_,root,ready,one,after,blocks,slots,after.same.trans ctx.table⟩
  intro no
  simpa [guard,no,List.all_eq_true,reads] using allowed

-- 在任意更新前缀，事件都落在原实例内，且不与其他活槽重叠。
theorem pinned (ctx : Context st ns f) (pass : lower st read write p = some q)
    {part : List Proposal} (pre : part <+: Views.changes p.window.updates) :
    ∃ mid, Storage.run (storage st p) part = some mid ∧ mid.table.live q.slot = true ∧
      mid.block q.slot = p.layout.block q.slot ∧
      ∀ e ∈ q.events, Split.Contains (p.layout.block q.slot) e.addr ∧
        mid.memory e.addr = some (p.layout.block q.slot).backing ∧
        ∀ t, q.slot ≠ t → mid.table.live t = true → ¬ Split.Contains (mid.block t) e.addr := by
  obtain ⟨_,_,root,ready,one,_⟩ := checked ctx pass
  obtain ⟨r,mid,_,atRoot,ran,live,fixed,_,_,_,safe⟩ := Views.pinned ready one pre
  change f.env p.window.root = some r at atRoot
  rw [ctx.env,root] at atRoot
  cases atRoot
  refine ⟨mid,ran,live,fixed,?_⟩
  intro e mem
  obtain ⟨inside,back,away,_⟩ := safe e mem
  exact ⟨inside,back,away⟩

theorem shared_unchanged (ctx : Context st ns f) (pass : lower st read false p = some q)
    {part : List Split.Event} (pre : part <+: q.events) (initial : Split.Bytes) :
    (part.foldl Split.apply initial).data = initial.data := by
  have onlyRead : ∀ e ∈ part, e.action = .read :=
    fun e mem => (checked ctx pass).2.1 rfl e (pre.subset mem)
  clear pre
  induction part generalizing initial with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih _ (fun a h => onlyRead a (List.mem_cons_of_mem _ h))]
    simp [Split.apply,onlyRead e (by simp)]

end SHITalgebra.L1.UnifiedViews
