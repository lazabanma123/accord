import Accord.Proof.ActiveFacts

/-! 只有解释器实际读了相应变量、比较且取出条件值，才筛选返回行。
    变量重写、非相等运算以及循环边界都不能沿用旧条件。 -/
namespace Accord.Active
open Run Run.Physical Run.Entry FrameInputs Acceptance

variable {s : State} {f g : Frame} {other : List Nat} {op : Op} {ps : Array Procedure}
    {d k : Nat} {n : Int} {side : Bool} {c : Case}

private theorem compare {tk r} (top : OnStack f (.compare k n))
    (ok : step ps d f (.binary tk .eq r) = .ok g) :
    OnStack g (.decision k n) := by
  obtain ⟨v,vs,h,stk⟩ := top
  cases v <;> simp [step,executeOp,popInt,pop,stk,binary] at ok <;>
    (repeat' first | contradiction | split at ok) <;>
    cases ok <;> exact ⟨_,vs,h,by simp_all⟩

theorem advance_mark (top : OnStack f s.top) (ok : step ps d f op = .ok g) :
    OnStack g (mark s op) := by
  cases op <;> try trivial
  case push value =>
    simp only [step,executeOp] at ok
    cases ok
    cases eq : s.top <;> rw [eq] at top <;> simp only [mark,eq] <;> try exact ⟨_,rfl⟩
    obtain ⟨v,vs,h,stk⟩ := top
    exact ⟨v,vs,h,by simp [stk]⟩
  case get x =>
    simp only [step,executeOp] at ok
    split at ok
    · cases ok; exact ⟨_,_,by assumption,rfl⟩
    contradiction
  case binary t b r =>
    cases b <;> try trivial
    cases eq : s.top <;> rw [eq] at top <;> simp only [mark,eq] <;> try trivial
    exact compare top ok

theorem updated_reads (haveRead : Reads f s.pushed) (ok : step ps d f op = .ok g) :
    Reads g (recorded s op) := by
  cases op <;> try simp [recorded,Reads]
  case push n =>
    simp only [step,executeOp] at ok
    cases ok
    intro i v hit
    cases i with
    | zero => simp at hit; cases hit; rfl
    | succ i => exact haveRead (i := i) hit
  case get k =>
    simp only [step,executeOp] at ok
    split at ok
    · rename_i a eq
      cases ok
      intro i v hit
      cases i with
      | zero => simp at hit; cases hit; exact eq.symm
      | succ i => exact haveRead (i := i) hit
    contradiction

private theorem inserted (top : OnStack f (.literal n))
    (ok : step ps d f (.set k) = .ok g) :
    g.vars[k]? = some (.scalar n) := by
  obtain ⟨vs,stk⟩ := top
  simp [step,executeOp,pop,stk] at ok
  cases ok
  simp

theorem copied {xs : Facts} (known : Knows f xs)
    (stack : OnStack f s.top) (ok : step ps d f op = .ok g)
    (ch : Changes f g (touched op) other) : Knows g (forward xs s.top op) := by
  have rest := known.keep ch
  cases op <;> try exact rest
  case set x =>
    cases tag : s.top <;> rw [tag] at stack <;> simp only [forward] <;> try exact rest
    case read y =>
      cases value : xs.lookup y
      · exact rest
      case some n =>
        obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp value
        have got := known (k := y) (n := n) (by rw [eq]; simp)
        obtain ⟨v,vs,get,stk⟩ := stack
        rw [got] at get
        cases get
        intro i m hit
        rcases List.mem_cons.mp hit with same|next
        · cases same; exact inserted ⟨_,stk⟩ ok
        exact rest next

theorem advance_facts (h : Fits s f) (ok : step ps d f op = .ok g)
    (ch : Changes f g (touched op) other) : Knows g (constants s op) := by
  have rest := copied h.certain h.stack ok ch
  cases op <;> try exact rest
  case set x =>
    have top := h.stack
    cases eq : s.top <;> rw [eq] at top rest <;> simp only [constants,eq] <;> try exact rest
    intro i n mem
    rcases List.mem_cons.mp mem with same|other
    · cases same; exact inserted top ok
    exact rest other

private theorem selected (top : OnStack f (.decision k n))
    (cond : popCond f = .ok (side,g)) (known : Knows f c.facts) :
    consistent k n side c := by
  obtain ⟨a,vs,src,stk⟩ := top
  simp [popCond,popInt,pop,stk] at cond
  obtain ⟨rfl,rfl⟩ := cond
  apply List.all_eq_true.mpr
  rintro ⟨x,y⟩ mem
  by_cases eq : x = k
  · subst x
    have same := known mem
    rw [src] at same
    cases same
    by_cases yes : a = n <;> simp [yes]
  simp [eq]

theorem Fits.choose (h : Fits s f) (ok : popCond f = .ok (side,g)) :
    Fits (Active.choose s side) g := by
  have known : reachable s side := by
    have top := h.stack
    cases tag : s.top <;> simp only [reachable,tag] <;> try rfl
    rw [tag] at top
    exact selected (c := {facts := s.facts}) top ok h.certain
  rw [Active.choose,ite_eq_left known]
  obtain ⟨w,m,v,bound⟩ := h.cases
  have top := h.stack
  have hit : w ∈ (filtered s side).cases := by
    cases tag : s.top <;> rw [tag] at top <;> simp only [filtered,tag] <;> try exact m
    exact List.mem_filter.mpr ⟨m,selected top ok v⟩
  have same := ok
  unfold popCond at same
  obtain ⟨⟨_,_⟩,pop,eq⟩ := bind_ok same
  cases eq
  rw [popInt_shape pop]
  cases mark : s.top <;> simp only [filtered,mark] at hit ⊢ <;>
    exact ⟨h.certain,⟨w,hit,v,bound⟩,trivial,
      Exports.restrict h.exportRow (fun _ => rfl) (List.Subset.refl _) rfl,by simp [Reads]⟩

end Accord.Active
