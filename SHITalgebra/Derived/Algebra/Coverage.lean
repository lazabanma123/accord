import SHITalgebra.Core.Owner.Preserves
import SHITalgebra.Derived.Algebra.ReleaseOrder

/-! 对每条跨槽依赖，分析一段代码得到两项结论。
释放顺序允许这条边。若子槽未必释放，出口必须继续记录这条边。 -/
namespace SHITalgebra.E.Dep.Flow.ReleaseOrder
open Owner
open Renew (Cursor Cmd OK)

def providers (s : Cursor) : Set Slot := OrderDual.ofDual (obligations s).2

variable {s t u : Cursor} {a b : Summary}

theorem compatible_delta : compatibleWith s t (allows a) = true ↔
    providers t ⊆ providers s ∧ demands s \ demands t ⊆ guarantees a := by
  rw [compatibleWith_iff]
  constructor
  · exact fun ⟨roles,edges⟩ => ⟨fun {_} h => roles _ h,
      by rintro ⟨_,_⟩ h; exact edges h.1 h.2⟩
  · exact fun ⟨roles,edges⟩ => ⟨fun _ h => roles h,
      fun c p h fresh => @edges (c,p) ⟨h,fresh⟩⟩

def Covers (s u : Cursor) (d : Summary) : Prop :=
  ∀ ⦃c p⦄, (c,p) ∈ s.links → c ≠ p →
    allows d c p = true ∧ (c ∈ d.must ∨ (c,p) ∈ u.links)

theorem Covers.subset (h : Covers s u a)
    (distinct : ∀ ⦃c p⦄, (c,p) ∈ s.links → c ≠ p) :
    demands s ⊆ guarantees a := by
  rintro ⟨c,p⟩ edge
  exact (h edge (distinct edge)).1

theorem Covers.compatible (base : Covers t u a)
    (distinct : ∀ ⦃c p⦄, (c,p) ∈ s.links → c ≠ p) :
    compatibleWith s t (allows a) = true ↔
      providers t ⊆ providers s ∧ demands s ⊆ guarantees a := by
  rw [compatible_delta]
  refine and_congr_right fun _ => ⟨?_,fun h _ mem => h mem.1⟩
  rintro fresh ⟨c,p⟩ edge
  by_cases old : (c,p) ∈ t.links
  · exact (base old (distinct edge)).1
  · exact fresh ⟨edge,old⟩

-- 单条入口依赖的去向。拒绝由 Step 的 none 表示，解除是一个成功出口。
inductive Obligation where
  | done
  | pending (child parent : Slot)
  deriving DecidableEq, Repr

def advance (d : Summary) : Contract.Step Obligation
  | .done => some .done
  | .pending c p =>
    if allows d c p then
      some (if d.must.contains c then .done else .pending c p)
    else none

def accepts (q : Set (Slot × Slot)) : Obligation → Prop
  | .done => True
  | .pending c p => (c,p) ∈ q

theorem wp_pending (d : Summary) (q : Set (Slot × Slot)) (c p : Slot) :
    Contract.wp (advance d) (accepts q) (.pending c p) ↔
      allows d c p = true ∧ (c ∈ d.must ∨ (c,p) ∈ q) := by
  by_cases ok : allows d c p = true <;> by_cases mem : c ∈ d.must <;>
    simp [Contract.wp,advance,ok,mem,accepts]

theorem advance_seq (a b : Summary) :
    advance (seq a b) = Contract.seq (advance a) (advance b) := by
  funext e
  cases e with
  | done => rfl
  | pending c p =>
    have mem : c ∈ (seq a b).must ↔ c ∈ a.must ∨ c ∈ b.must := List.mem_append
    by_cases first : c ∈ a.must <;> by_cases ok : allows a c p = true <;>
      simp [Contract.seq,advance,seq_iff,mem,first,ok]

def cross (s : Cursor) : Set (Slot × Slot) := {e ∈ demands s | e.1 ≠ e.2}

theorem covers_contract : Covers s u a ↔
    Contract.Preserves (advance a) (fun _ => True) (accepts (cross s)) (accepts (cross u)) := by
  rw [Contract.preserves_iff]
  simp only [and_true,forall_const]
  constructor
  · intro h e input
    cases e with
    | done => exact ⟨.done,rfl,trivial⟩
    | pending c p =>
      obtain ⟨order,rest⟩ := h input.1 input.2
      exact (wp_pending ..).mpr ⟨order,rest.imp_right fun edge => ⟨edge,input.2⟩⟩
  · intro h c p edge ne
    obtain ⟨order,rest⟩ := (wp_pending ..).mp (h (.pending c p) ⟨edge,ne⟩)
    exact ⟨order,rest.imp_right fun mem => mem.1⟩

theorem Covers.chain (l : Covers s t a) (r : Covers t u b) : Covers s u (seq a b) := by
  rw [covers_contract,advance_seq]
  exact Contract.compose (covers_contract.mp l) (covers_contract.mp r) (fun _ h _ => h)

-- 只追踪入口这条旧边。它可以解除，但不允许变成另一条边。
theorem Covers.holds (h : Covers s u a) {H : Obligation → Prop} (done : H .done) :
    Contract.Preserves (advance a) H (accepts (cross s)) (accepts (cross u)) := by
  intro e pre held
  obtain ⟨out,pass,post,_⟩ := covers_contract.mp h e pre trivial
  refine ⟨out,pass,post,?_⟩
  cases e with
  | done => cases pass; exact done
  | pending c p =>
    simp only [advance] at pass
    split at pass
    · cases pass
      split <;> assumption
    · contradiction

-- 各轮可用不同的摘要，只需逐个保持同一张跨槽依赖表。
theorem covered_prefix {ds xs : List Summary} (each : ∀ d ∈ ds, Covers s s d)
    (part : xs <+: ds) {e : Obligation} (input : accepts (cross s) e) :
    ∃ out, Contract.run (xs.map advance) e = some out ∧
      (out = e ∨ out = .done) ∧ accepts (cross s) out := by
  let H := fun out => (out = e ∨ out = Obligation.done) ∧ accepts (cross s) out
  have chain : Contract.Chain H (accepts (cross s)) (ds.map advance) (accepts (cross s)) := by
    apply Contract.invariant_chain
    intro f mem
    obtain ⟨d,inList,rfl⟩ := List.mem_map.mp mem
    exact (each d inList).holds ⟨.inr rfl,trivial⟩
  exact chain.at_prefix (part.map advance) input ⟨.inl rfl,input⟩

theorem Covers.choice (l : Covers s t a) (r : Covers s u b) :
    Covers s (join t u) (branch a b) := by
  intro c p edge ne
  obtain ⟨left,one⟩ := l edge ne
  obtain ⟨right,two⟩ := r edge ne
  refine ⟨branch_iff.mpr ⟨left,right⟩,?_⟩
  simp only [branch,List.mem_filter,List.contains_iff_mem,links_iff]
  grind

theorem Covers.repeatable (h : Covers s u a) : Covers s s (loop a) :=
  fun _ _ edge ne => ⟨(h edge ne).1,.inr edge⟩

theorem Covers.restrict (h : Covers t u a) (le : included s t = true) : Covers s u a :=
  fun _ _ edge => h ((obligations_le.mp (included_iff.mp le)).1 _ edge)

theorem Covers.extend (h : Covers t t a) (ok : compatibleWith s t (allows a) = true) :
    Covers s (join t s) a := by
  intro c p edge ne
  refine ⟨?_,.inr (links_iff.mpr (.inr edge))⟩
  by_cases old : (c,p) ∈ t.links
  · exact (h old ne).1
  · exact (compatibleWith_iff.mp ok).2 edge old

private theorem surviving {ops : List Op} {table : Table} {c : Slot}
    (run : execute Table.step s.frame.table ops = some table)
    (short : ops = [] ∨ ∃ op, ops = [op])
    (live : s.frame.table.live c = true) (kept : c ∉ (single ops).must)
    (direct : ∀ r, ops ≠ [.use (.ref r) .free]) : table.live c = true := by
  rcases short with rfl | ⟨op,rfl⟩
  · cases run; exact live
  cases op with
  | create =>
    simp [execute,Table.step] at run
    rw [← run.2]
    simp [put,live]
  | use place action =>
    obtain ⟨_,one,done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    obtain ⟨x,slot,more⟩ := Option.bind_eq_some_iff.mp one
    split at more <;> cases more
    cases action with
    | read | write | bind => exact live
    | free =>
      cases place with
      | ref r => exact (direct r rfl).elim
      | slot y =>
        cases slot
        simp [single] at kept
        simp [Table.applyAt,put,kept,live]

private theorem piece {i : Cmd} (ok : OK s) (pass : Renew.step s i = some t) :
    ∃ ops, resolve s.frame.env i.instr = some (t.frame.env,ops) ∧ Covers s t (single ops) := by
  obtain ⟨advance,good,_⟩ := Renew.stepped pass
  obtain ⟨⟨_,_⟩,lo,more⟩ := Option.bind_eq_some_iff.mp (Frame.advance_iff.mp advance)
  obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨⟨_,ops⟩,res,tail⟩ := Option.bind_eq_some_iff.mp lo
  simp [lower] at tail
  rw [← tail.2] at run
  rw [tail.1] at res
  have facts : (ops = [] ∨ ∃ op, ops = [op]) ∧ ∀ r, ops ≠ [.use (.ref r) .free] := by
    generalize i.instr = op at res
    cases op <;> simp [resolve,Option.bind_eq_some_iff] at res <;> grind
  refine ⟨ops,res,?_⟩
  intro c p edge ne
  have release (a : Slot) :
      a ∈ (single ops).must ↔ ops = [.use (.slot a) .free] := by
    unfold single
    split <;> simp_all; grind
  have allow : allows (single ops) c p = true ↔ ops ≠ [.use (.slot p) .free] := by
    unfold single
    split <;> simp [allows]; grind
  rw [allow]
  by_cases gone : c ∈ (single ops).must
  · exact ⟨by rw [(release c).mp gone]; simp [ne],.inl gone⟩
  have live := surviving run facts.1 (ok.current edge) gone facts.2
  have kept := Renew.carried pass edge live
  refine ⟨?_,.inr kept⟩
  have parent := good.valid kept live
  intro eq
  rw [eq] at run
  simp [execute,Table.step,Table.lookup] at run
  rw [← run.2] at parent
  simp [Table.applyAt,put] at parent

theorem checked {ops : List Cmd} (ok : OK s) (pass : Renew.run s ops = some u) :
    Covers s u (scan s.frame.env (ops.map Cmd.instr)) := by
  induction ops generalizing s with
  | nil =>
    cases pass
    exact fun _ _ edge _ => ⟨rfl,.inr edge⟩
  | cons i ops ih =>
    obtain ⟨t,one,rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,res,head⟩ := piece ok one
    simp only [List.map_cons,scan,res]
    exact head.chain (ih (Renew.stepped one).2.1 rest)

theorem independent_all {ops : List Cmd} (e : Env) (simple : ops.all independentCmd = true)
    (c p : Slot) : allows (scan e (ops.map Cmd.instr)) c p = true := by
  induction ops generalizing e with
  | nil => rfl
  | cons i ops ih =>
    simp only [List.all_cons,Bool.and_eq_true] at simple
    rw [List.map_cons,scan]
    split
    · rfl
    · rename_i f os res
      refine seq_iff.mpr ⟨?_,.inr (ih f simple.2)⟩
      obtain ⟨head,_⟩ := simple
      cases i with
      | free => contradiction
      | event event =>
        cases event <;> simp [independentCmd] at head
        all_goals
          simp [Cmd.instr,Creation.Event.instr,resolve,Option.bind_eq_some_iff] at res
          grind [single,allows]

end SHITalgebra.E.Dep.Flow.ReleaseOrder
