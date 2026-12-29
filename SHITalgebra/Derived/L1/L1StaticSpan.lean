import SHITalgebra.Derived.L1.L1StaticBackedge

/-! 用容器块的保守边界检查回边。空样本与非空样本都按可能创建并释放元素处理。 -/
namespace SHITalgebra.L1.Metadata.Static
open Owner Unified
open Unwind (ByteTree Piece)

def bounds : ByteTree → Tree → Span
  | .elements .., t => {span t with add := true, drop := true}
  | .seq x y, .seq a b => (bounds x a).seq (bounds y b)
  | .branch x y, .branch a b => (bounds x a).branch (bounds y b)
  | .loop x, .loop a => (bounds x a).loop
  | _, t => span t

structure Covers (u v : Span) : Prop where
  add : u.add = false → v.add = false
  drop : u.drop = false → v.drop = false
  ordered : u.ordered → v.ordered
  valid : u.valid → v.valid
  fork : u.fork = v.fork
  needs : u.needsSubset = false → v.needsSubset = false

variable {a b c d : Span}

theorem Covers.seq (l : Covers a b) (r : Covers c d) :
    Covers (a.seq c) (b.seq d) := by
  constructor <;> simp only [Span.seq,Bool.or_eq_false_iff,Bool.and_eq_true,
    Bool.or_eq_true,Bool.not_eq_true'] <;>
    grind [Covers]

theorem Covers.branch (l : Covers a b) (r : Covers c d) :
    Covers (a.branch c) (b.branch d) := by
  constructor <;> simp only [Span.branch,Bool.or_eq_false_iff,Bool.and_eq_true] <;>
    grind [Covers]

theorem conservative (bytes : ByteTree) (t : Tree) : Covers (bounds bytes t) (span t) := by
  induction bytes generalizing t with
  | elements => exact ⟨by simp [bounds],by simp [bounds],fun h => h,fun h => h,rfl,id⟩
  | seq x y l r =>
    cases t with
    | seq a b => exact (l a).seq (r b)
    | _ => exact ⟨id,id,id,id,rfl,id⟩
  | branch x y l r =>
    cases t with
    | branch a b => exact (l a).branch (r b)
    | _ => exact ⟨id,id,id,id,rfl,id⟩
  | loop x ih =>
    cases t with
    | loop a =>
      refine ⟨id,id,id,?_,rfl,id⟩
      intro h
      obtain ⟨ok,order⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨(ih a).valid ok,(ih a).ordered order⟩
    | _ => exact ⟨id,id,id,id,rfl,id⟩
  | _ => exact ⟨id,id,id,id,rfl,id⟩

def profile (q : Piece) := (parse q.bytes q.code).map (bounds q.bytes)

private theorem profile_seq (a b : Piece) :
    profile (a.seq b) = (do return (← profile a).seq (← profile b)) := by
  simp only [profile,Piece.seq,parse]
  cases parse a.bytes a.code <;> cases parse b.bytes b.code <;> rfl

private theorem profile_branch (a b : Piece) :
    profile (a.branch b) = (do return (← profile a).branch (← profile b)) := by
  simp only [profile,Piece.branch,parse]
  cases parse a.bytes a.code <;> cases parse b.bytes b.code <;> rfl

private theorem profile_loop (a : Piece) :
    profile a.repeatBody = (profile a).map Span.loop := by
  simp only [profile,Piece.repeatBody,parse]
  cases parse a.bytes a.code <;> rfl

def instrSpan (i : Instr) := actionSpan (.op i)
def phases (xs : List Instr) := xs.foldr (fun i s => (instrSpan i).seq s) ({} : Span)

private theorem block_span (xs : List Instr) : span (block xs) = phases xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases xs with
    | nil => cases i <;> rfl
    | cons j ys =>
      change (actionSpan (.op i)).seq (span (block (j :: ys))) = _
      rw [ih]; rfl

theorem element_span (box base : Nat) (xs : List Instr) :
    span (elementOps box base xs) = phases xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [elementOps,span,ih]; cases i <;> rfl

private theorem linear (xs : List Instr) : (phases xs).fork = false ∧
    (phases xs).needsSubset = false ∧ (phases xs).valid = true := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i xs ih =>
    change ((instrSpan i).seq (phases xs)).fork = false ∧
      ((instrSpan i).seq (phases xs)).needsSubset = false ∧
      ((instrSpan i).seq (phases xs)).valid = true
    cases i <;> simp [instrSpan,actionSpan,Span.seq,ih]

theorem ordered_block {xs : List Instr} (h : ElementBlock xs) :
    (phases xs).ordered = true := by
  obtain ⟨es,ns,rfl⟩ := h
  induction es with
  | nil =>
    suffices (phases (ns.map Instr.free)).add = false ∧
        (phases (ns.map Instr.free)).ordered = true from
      this.2
    induction ns with
    | nil => exact ⟨rfl,rfl⟩
    | cons n ns ih =>
      change (Span.seq {drop := true} (phases (ns.map Instr.free))).add = false ∧
        (Span.seq {drop := true} (phases (ns.map Instr.free))).ordered = true
      simp [Span.seq,ih]
  | cons e es ih =>
    have noDrop : (instrSpan e.instr).drop = false ∧ (instrSpan e.instr).ordered = true := by cases e <;> exact ⟨rfl,rfl⟩
    have prepend (i : Instr) (tail : List Instr) :
        phases (i :: tail) = (instrSpan i).seq (phases tail) := rfl
    simp [prepend,Span.seq,noDrop,ih]

private theorem profile_elements (l : RecGrow.Layout) {xs : List Instr} (h : ElementBlock xs) :
    profile (Unified.elements l xs) = some {add := true,drop := true} := by
  change some (bounds (.elements l.box l.base) (elementOps l.box l.base xs)) = _
  simp [bounds,element_span,ordered_block h,linear xs]

private theorem phases_parallel (front back : List Instr) (t : List Storage.SplitCommute.Tagged) :
    phases (front ++ (UnifiedParallel.ops t ++ back)) = phases (front ++ back) := by
  suffices h : phases (UnifiedParallel.ops t ++ back) = phases back by
    unfold phases at *
    rw [List.foldr_append,h,List.foldr_append]
  induction t with
  | nil => rfl
  | cons e es ih =>
    change (instrSpan (E.Dep.Flow.Parallel.emit (Storage.SplitCommute.event e)).instr).seq
      (phases (UnifiedParallel.ops es ++ back)) = _
    rw [ih]
    unfold E.Dep.Flow.Parallel.emit
    split <;> simp [instrSpan,E.Dep.Renew.Cmd.instr,Creation.Event.instr,actionSpan,Span.seq]

theorem profile_same {x y : Piece} (rel : Corresponds x y) : profile x = profile y := by
  induction rel with
  | identical => rfl
  | seq _ _ l r => rw [profile_seq,profile_seq,l,r]
  | branch _ _ l r => rw [profile_branch,profile_branch,l,r]
  | loop _ ih => rw [profile_loop,profile_loop,ih]
  | elements _ l r => rw [profile_elements _ l,profile_elements _ r]
  | schedule =>
    simp only [profile,Piece.block,parse,Option.map_some,bounds,block_span,phases_parallel]

end SHITalgebra.L1.Metadata.Static
