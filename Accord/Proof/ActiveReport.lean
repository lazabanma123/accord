import Accord.Proof.ActiveInvariant

/-! 过程摘要记录实参空列和返回行。循环的约束直接由读写位置导出。
    候选表的生成策略不参与这些结论。 -/
namespace Accord.Active
open Run Run.Physical Acceptance

structure Good (table : Table) (name : String) (r : Report) : Prop where
  sent : r.calls ⊆ table.entries
  rows : r.results ⊆ table.results name
  packed : r.packed

structure Valid (table : Table) (ps : Array Procedure) : Prop where
  verified : ∀ p ∈ ps, validate table p
  entry : ∀ p ∈ ps, PortScan.usesEmpty ps p.name → table.accepts p.name

def Starts (table : Table) (s : State) (f : Frame) : Code → Prop
  | c@(.loop ..) => Bound table (stable table s c) f
  | _ => Bound table s f

def Evidence (r : Report) (f : Frame) := ∃ c ∈ r.replies, Represents f c

def Arrives (table : Table) (name : String)
    (r : Report) (f : Frame) : Option Exit → Prop
  | none => Bound table r.post f
  | some .returned => (Offered table name f ∧ f.vacant ⊆ r.exits) ∧ StoredShape.Trees table.bound f table.rule ∧ Evidence r f
  | some _ => StoredShape.Trees table.bound f table.rule

variable {table : Table} {s u : State} {a f g : Frame} {test ops : List Op}
    {ps : Array Procedure} {d : Nat} {sub : ChildProof} {name : String}
    {r t : Report} {p : Procedure} {body c : Code} {out : Option Exit}

private theorem round_post {post} (kept : roundPost table s c = some post) :
    post = (scan table s c).post := by
  induction c generalizing s post with
  | block =>
    rw [roundPost] at kept
    exact (Option.some.inj kept).symm
  | seq a b left right =>
    rw [roundPost] at kept
    obtain ⟨mid,yes,more⟩ := Option.bind_eq_some_iff.mp kept
    obtain rfl := left yes
    rw [scan]
    exact right more
  | branch a b left right =>
    rw [roundPost] at kept
    obtain ⟨l,yes,more⟩ := Option.bind_eq_some_iff.mp kept
    obtain ⟨r,no,done⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl := left yes
    obtain rfl := right no
    rw [scan]
    exact (Option.some.inj done).symm
  | exit d => cases d <;> simp [roundPost,scan] at kept ⊢; exact kept.symm
  | loop =>
    simp only [roundPost, ↓reduceIte, Option.some.injEq] at kept
    exact kept.symm

private theorem round_exit {xs} (path : ExecutionPath c xs out)
    {post} (kept : roundPost table s c = some post) :
    out = none ∨ out = some .returned := by
  induction path generalizing s post with
  | block => exact .inl rfl
  | @exit d => cases d <;> simp [roundPost] at kept ⊢
  | next _ _ _ right =>
    rw [roundPost] at kept
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp kept
    exact right tail
  | skip _ left | left _ left =>
    rw [roundPost] at kept
    obtain ⟨_,yes,_⟩ := Option.bind_eq_some_iff.mp kept
    exact left yes
  | right _ right =>
    rw [roundPost] at kept
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp kept
    obtain ⟨_,no,_⟩ := Option.bind_eq_some_iff.mp more
    exact right no
  | done | stop => exact .inl rfl
  | ret => exact .inr rfl
  | again _ _ _ _ ih => exact ih kept

/-- 只核对会继续执行的出口。不能取得或验证回边摘要时，沿用全体写集上界。 -/
theorem iteration {xs} (walk : Walk ps d sub a f xs g) (moves : Flow table xs f g)
    (path : ExecutionPath body xs out) (later : out ≠ some .returned)
    (h : Fits (stable table s (.loop test body)) f)
    (endAt : Arrives table name (scan table (stable table s (.loop test body)) body) g out) :
    Fits (stable table s (.loop test body)) g := by
  simp only [stable,loopEntry] at h endAt ⊢
  split at h
  · rename_i withinRows
    rw [ite_eq_left withinRows] at endAt ⊢
    have yes := (Bool.and_eq_true_iff.mp withinRows).2
    rw [Option.any_eq_true] at yes
    obtain ⟨last,ran,check⟩ := yes
    obtain rfl := (round_exit path ran).resolve_right later
    obtain rfl := round_post ran
    exact endAt.1.reenter check rfl rfl
  rename_i bad
  rw [ite_eq_right bad]
  exact whole_round walk moves path h

theorem from_check (pass : check ps) : Valid (infer ps) ps := by
  have all := Array.all_eq_true_iff_forall_mem.mp pass
  refine ⟨fun p mem => (Bool.and_eq_true_iff.mp (all p mem)).1,?_⟩
  intro p mem empty
  have why := (Bool.and_eq_true_iff.mp (all p mem)).2
  simpa [empty] using (Bool.and_eq_true_iff.mp why).1

theorem Bound.report_here (input : Bound table (table.start p.name) f) :
    report table p = scan table (table.start p.name) p.code := by
  simp only [report,Table.focus,input.admitted,↓reduceIte]

theorem provisions (ok : Valid table ps) (member : p ∈ ps) :
    ((∀ i ∈ (report table p).exits, p.output ≠ some i) ∨
      (Activation.checked p ∧ ∀ i ∈ Activation.demand p, i ∉ table.inputs p.name)) ∧
    Good table p.name (report table p) := by
  have h := ok.verified p member
  simp only [validate,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_,stored⟩,live⟩,_⟩,sent⟩,rows⟩ := h
  refine ⟨?_,?_,?_,stored⟩
  · rcases Bool.or_eq_true_iff.mp live with clear|need
    · left
      intro i mem out
      simp [out,mem] at clear
    obtain ⟨proof,absent⟩ := Bool.and_eq_true_iff.mp need
    exact .inr ⟨proof,by simpa using absent⟩
  · exact fun i m => List.contains_iff_mem.mp (List.all_eq_true.mp sent i m)
  exact fun i m => List.contains_iff_mem.mp (List.all_eq_true.mp rows i m)

theorem accounted (ok : Valid table ps) (member : p ∈ ps)
    (bound : g.vacant ⊆ (report table p).exits) :
    Returned table p.name p.modes.length g := by
  have h := ok.verified p member
  simp only [validate,Bool.and_eq_true] at h
  intro i m le
  have seen := List.all_eq_true.mp h.1.1.2 i (bound m)
  simpa [Nat.not_lt_of_ge le] using seen

theorem reply (ok : Valid table ps) (member : p ∈ ps)
    (w : Evidence (report table p) f) : Reply table p f := by
  obtain ⟨c,m,h⟩ := w
  have pass := ok.verified p member
  simp only [validate,Bool.and_eq_true] at pass
  exact summarized h (List.contains_iff_mem.mp (List.all_eq_true.mp pass.1.1.1.1.1 c m))

theorem Evidence.left (w : Evidence r f) : Evidence (combine r t s) f := by
  obtain ⟨c,mem,view⟩ := w
  exact ⟨_,List.mem_append_left _ mem,view⟩

theorem Evidence.right (w : Evidence t f) : Evidence (combine r t s) f := by
  obtain ⟨c,mem,view⟩ := w
  exact ⟨_,List.mem_append_right _ mem,view⟩

theorem Bound.choose {side} (h : Bound table s f) (pop : popCond f = .ok (side,g)) :
    Bound table (Active.choose s side) g := ⟨h.1.choose pop,h.2.test pop⟩

theorem Bound.starts (h : Bound table s f) (c : Code) : Starts table s f c := by
  cases c <;> try exact h
  exact ⟨h.1.stabilize _,h.2⟩

theorem Starts.clock (h : Starts table s f c) (clk : tick f = .ok g) : Starts table s g c := by
  cases c <;> exact Bound.clock h clk

theorem separated (h : Good table name (combine r t s)) :
    Good table name r ∧ Good table name t := by
  obtain ⟨sent,rows,pack⟩ := h
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pack
  exact ⟨⟨fun _ m => sent (List.mem_append_left _ m),fun _ m => rows (List.mem_append_left _ m),left⟩,
    ⟨fun _ m => sent (List.mem_append_right _ m),fun _ m => rows (List.mem_append_right _ m),right⟩⟩

theorem loop_checks (h : Good table name (scan table s (.loop test body))) :
    let round := Active.stable table s (.loop test body)
    ((block table round test).calls ⊆ table.entries ∧ (block table round test).packed) ∧ Good table name (scan table round body) := by
  rw [scan] at h
  obtain ⟨sent,rows,pack⟩ := h
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pack
  exact ⟨⟨fun _ m => sent (List.mem_append_left _ m),left⟩,fun _ m => sent (List.mem_append_right _ m),rows,right⟩

theorem Fits.alternative (h : Fits s f) : ∃ c ∈ alternatives s, Knows f c.facts ∧ f.vacant ⊆ c.holes := by
  obtain ⟨c,mem,known,sub⟩ := h.cases
  refine ⟨_,List.mem_map.mpr ⟨c,mem,rfl⟩,?_,fun _ m => List.mem_eraseDups.mpr (sub m)⟩
  intro i k hit
  exact (List.mem_append.mp (List.mem_eraseDups.mp hit)).elim (fun m => h.certain m) (fun m => known m)

private theorem Fits.merge_into {cases : List Case} {rows : List Row} (h : Fits s f)
    (cs : alternatives s ⊆ cases) (rs : s.exports ⊆ rows) :
    Fits {cases, exports := rows} f := by
  obtain ⟨c,mem,know,sub⟩ := h.alternative
  obtain ⟨r,there,ok⟩ := h.exportRow
  exact ⟨by simp [Knows],⟨c,cs mem,know,by simpa using sub⟩,trivial,⟨r,rs there,ok⟩,by simp [Reads]⟩

theorem merged (h : Arrives table name r f out ∨ Arrives table name t f out) :
    Arrives table name (combine r t (join r.post t.post)) f out := by
  cases out
  · rcases h with ⟨x,trees⟩|⟨y,trees⟩
    · exact ⟨Fits.merge_into x (fun _ m => List.mem_eraseDups.mpr (List.mem_append_left _ m))
        (fun _ m => List.mem_eraseDups.mpr (List.mem_append_left _ m)),trees⟩
    exact ⟨Fits.merge_into y (fun _ m => List.mem_eraseDups.mpr (List.mem_append_right _ m))
      (fun _ m => List.mem_eraseDups.mpr (List.mem_append_right _ m)),trees⟩
  case some e =>
    cases e <;> try exact h.elim id id
    rcases h with ⟨⟨row,mem⟩,trees,w⟩|⟨⟨row,mem⟩,trees,w⟩
    · exact ⟨⟨row,fun _ m => List.mem_append_left _ (mem m)⟩,trees,w.left⟩
    exact ⟨⟨row,fun _ m => List.mem_append_right _ (mem m)⟩,trees,w.right⟩

theorem then_last (h : Arrives table name t f out) :
    Arrives table name (combine r t t.post) f out := by
  cases out
  · exact h
  case some e =>
    cases e <;> try exact h
    exact ⟨⟨h.1.1,fun _ m => List.mem_append_right _ (h.1.2 m)⟩,h.2.1,h.2.2.right⟩

theorem then_first {e : Exit} (h : Arrives table name r f (some e)) :
    Arrives table name (combine r t t.post) f (some e) := by
  cases e <;> try exact h
  exact ⟨⟨h.1.1,fun _ m => List.mem_append_left _ (h.1.2 m)⟩,h.2.1,h.2.2.left⟩

end Accord.Active
