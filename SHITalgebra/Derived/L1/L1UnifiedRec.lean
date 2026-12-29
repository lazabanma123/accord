import SHITalgebra.Derived.L1.L1RecGroup

/-! 统一入口的递归调用。只把实参读写投影到调用者，局部资源由递归帧检查。
    一份有限的 E 计划覆盖任意深度的读写次序。计划允许额外的路径。 -/
namespace SHITalgebra.L1.UnifiedRec
open Owner Creation
open Recursion (Code Group Stack Activation)
open RecGroup (classify permitted)
open Unwind (Piece Context)
open E.Capability (Trace Key)

structure Site where
  shared : List Name := []
  owned : Aggregate.Value := .plain
  count : Nat
  defs : Fin count → Calls.Proc count
  target : Fin count

def Site.args (p : Site) : Direct.Site := {shared := p.shared, owned := p.owned}
def Site.group (p : Site) : Group p.count := fun j => (p.defs j).lower

def Site.observe (p : Site) (bits : List Bool) :=
  RecGroup.run p.args p.group [{code := p.group p.target}] bits

def Site.Returns (p : Site) (es : List Event) : Prop :=
  ∃ bits, p.observe bits = some ([],es)

-- call 只收集本帧后段。每个目标定义由下面的 finRange 单独遍历。
def actions {n : Nat} (a : Direct.Site) : Code n → List Event
  | .ret => []
  | .call _ k => actions a k
  | .branch l r => actions a l ++ actions a r
  | .op i k => match classify a i with
    | .arg e => e :: actions a k
    | _ => actions a k

def Site.events (p : Site) :=
  (List.finRange p.count).flatMap fun j => actions p.args (p.group j)

def Site.Accepts (p : Site) (st : State) :=
  Direct.Ready st p.args ∧ RecGroup.checkGroup p.args p.group = true

instance (p : Site) (st : State) : Decidable (p.Accepts st) := by
  unfold Site.Accepts
  infer_instance

variable {p : Site} {st : State} {f : E.State} {ns : List Name} {host : List Key}
  {bits : List Bool} {es : List Event}

private theorem listed (p : Site) (j : Fin p.count) :
    actions p.args (p.group j) ⊆ p.events :=
  fun _ mem => List.mem_flatMap.mpr ⟨j,by simp,mem⟩

private def Covered (p : Site) (s : Stack p.count) :=
  ∀ t ∈ s, actions p.args t.code ⊆ p.events

private theorem push {s : Stack p.count} {t : Activation p.count}
    (head : actions p.args t.code ⊆ p.events) (tail : Covered p s) :
    Covered p (t :: s) := by
  intro u mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact head
  · exact tail u rest

private theorem collected {s last : Stack p.count} (cover : Covered p s)
    (ran : RecGroup.run p.args p.group s bits = some (last,es)) : es ⊆ p.events := by
  induction bits generalizing s es with
  | nil => cases ran; simp
  | cons bit bits ih =>
    cases s with
    | nil => cases ran; simp
    | cons t tail =>
      have head := cover t (List.mem_cons_self ..)
      have rest : Covered p tail := fun u mem => cover u (List.mem_cons_of_mem _ mem)
      cases h : t.code with
      | ret =>
        cases done : Recursion.finish t <;> simp [RecGroup.run,h,Recursion.tick,done] at ran
        exact ih rest ran
      | call j k =>
        simp [RecGroup.run,h,Recursion.tick] at ran
        simp only [h,actions] at head
        exact ih (push (listed p j) (push head rest)) ran
      | branch l r =>
        simp [RecGroup.run,h,Recursion.tick] at ran
        simp only [h,actions] at head
        apply ih _ ran
        apply push _ rest
        cases bit
        · exact fun _ mem => head (List.mem_append_right _ mem)
        · exact fun _ mem => head (List.mem_append_left _ mem)
      | op i k =>
        cases kind : classify p.args i with
        | denied => simp [RecGroup.run,h,kind] at ran
        | frame =>
          cases done : evalWith Heap.step t.env t.heap [i] with
          | none => simp [RecGroup.run,h,kind,Recursion.tick,done] at ran
          | some pair =>
            obtain ⟨_,_⟩ := pair
            simp [RecGroup.run,h,kind,Recursion.tick,done] at ran
            simp only [h,actions,kind] at head
            exact ih (push head rest) ran
        | arg e =>
          simp only [h,actions,kind,List.cons_subset] at head
          simp only [RecGroup.run,h,kind] at ran
          obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨⟨_,_⟩,next,eq⟩ := Option.bind_eq_some_iff.mp more
          cases eq
          exact List.cons_subset.mpr ⟨head.1,ih (push head.2 rest) next⟩

private theorem legal {n : Nat} {a : Direct.Site} {c : Code n}
    (ok : RecGroup.rights a c = true) : (actions a c).all (permitted a) = true := by
  induction c with
  | ret => rfl
  | call _ _ ih => exact ih ok
  | branch _ _ ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    simp [actions,ih l,jh r]
  | op i k ih =>
    cases kind : classify a i <;> simp [RecGroup.rights,kind] at ok
    · simpa [actions,kind] using ih ok
    · simp [actions,kind,ok.1,ih ok.2]

-- 每一步只读共享参数或读写所持有的参数，调用者的资源表不变。
theorem step (ctx : Context st ns f) (ok : p.Accepts st) {e : Event} (mem : e ∈ p.events) :
    f.advance [e.instr] = some f := by
  obtain ⟨j,index,hit⟩ := List.mem_flatMap.mp mem
  have rights := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok.2).2 j index
  have can := List.all_eq_true.mp (legal rights) e hit
  cases e with
  | read x =>
    apply Unwind.read_step ctx
    by_cases own : x ∈ Aggregate.leaves p.args.owned
    · exact Option.isSome_iff_ne_none.mpr (ok.1.2.1 x own)
    simp [permitted,RecGroup.param,own] at can
    exact Option.isSome_iff_ne_none.mpr (by simpa [Direct.keep,own] using ok.1.2.2.1 x can)
  | write x v =>
    simp [permitted] at can
    have bound := Option.isSome_iff_ne_none.mpr (ok.1.2.1 x can)
    have checked := Unwind.statement (host := []) (s := .write x v) ctx bound
    obtain ⟨_,ran,eq⟩ := (E.verified checked.resource).2
      (L1.coverage (Run.write (x := x) (n := v))).observe
    exact eq rfl ▸ ran
  | _ => contradiction

def choices : List Event → Piece
  | [] => .block []
  | e :: rest => (Piece.block [e.instr]).branch (choices rest)

def Site.summary (p : Site) : Piece :=
  let one := choices p.events
  one.repeatBody

private theorem choices_ok (ctx : Context st ns f) (ok : p.Accepts st)
    (sub : es ⊆ p.events) : Loop.Valid host f f (choices es) := by
  induction es with
  | nil => exact Unwind.block_checked (Frame.advance_iff.mpr rfl)
  | cons e es ih =>
    obtain ⟨mem,rest⟩ := List.cons_subset.mp sub
    exact (Unwind.block_checked (step ctx ok mem)).branch (ih rest)

theorem checked (ctx : Context st ns f) (ok : p.Accepts st) :
    Loop.Valid host f f p.summary := by
  have one := choices_ok (host := host) ctx ok (List.Subset.refl p.events)
  exact ⟨by simp [Site.summary,Piece.repeatBody,E.Capability.Code.resources,E.build,one.resource,E.same],one.grants⟩

private theorem pick {e : Event} (mem : e ∈ es) :
    Trace (choices es).code (choices es).plan [e.instr] [] true := by
  induction es with
  | nil => contradiction
  | cons _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | more
    · exact .left (.resource .done)
    · exact .right (ih more)

private theorem waitChoice (xs : List Event) :
    Trace (choices xs).code (choices xs).plan [] [] false := by
  cases xs with
  | nil => exact .resource (.cut (by simp))
  | cons => exact .left (.resource (.cut (by simp)))

theorem in_events {last : Stack p.count} (ran : p.observe bits = some (last,es)) :
    es ⊆ p.events :=
  collected (p := p) (push (listed p p.target) (by simp [Covered])) ran

theorem covered {last : Stack p.count} (ran : p.observe bits = some (last,es)) :
    Trace p.summary.code p.summary.plan (es.map Event.instr) [] last.isEmpty := by
  have sub := in_events ran
  clear ran
  induction es with
  | nil =>
    cases last with
    | nil => exact .stop
    | cons => exact .inside (waitChoice p.events)
  | cons e rest ih =>
    obtain ⟨mem,more⟩ := List.cons_subset.mp sub
    exact Trace.again (pick mem) (ih more)

theorem prefix_safe (ctx : Context st ns f) (ok : p.Accepts st) (bits : List Bool) :
    ∃ last es, p.observe bits = some (last,es) ∧ RecGroup.Valid p.args last ∧
      Trace p.summary.code p.summary.plan (es.map Event.instr) [] last.isEmpty ∧
      f.advance (es.map Event.instr) = some f := by
  have valid : RecGroup.Valid p.args [{code := p.group p.target}] := by
    intro t mem
    have eq := List.mem_singleton.mp mem
    exact eq.symm ▸ RecGroup.entry ok.2 p.target
  obtain ⟨last,events,ran,safe,legalEvents⟩ := RecGroup.run_safe ok.2 valid bits
  refine ⟨last,events,ran,safe,covered (p := p) ran,?_⟩
  have sub := in_events (p := p) ran
  clear ran legalEvents
  induction events with
  | nil => exact Frame.advance_iff.mpr rfl
  | cons e _ ih =>
    obtain ⟨mem,more⟩ := List.cons_subset.mp sub
    exact Target.cat (step ctx ok mem) (ih more)

end SHITalgebra.L1.UnifiedRec
