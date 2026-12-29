import SHITalgebra.Derived.L1.L1StaticWindowInputs

/-! 核对擦除前后的出口形状。每个容器块单独检查来源，包含没有 C 的空块。 -/
namespace SHITalgebra.L1.Metadata.Static
open Owner Unified
open E.Capability (Key)
open Unwind (Piece ByteTree)

variable {host : List Key} {ds : List Decl} {fs : List Family} {a b : Piece}

def marked (host : List Key) (fs : List Family) : ByteTree → Bool
  | .elements box base => allowed host (resolve fs box base)
  | .seq a b | .branch a b => marked host fs a && marked host fs b
  | .loop b => marked host fs b
  | .window .. => false
  | .empty => true

def licensed (host : List Key) (ds : List Decl) (fs : List Family) (q : Piece) :=
  marked host fs q.bytes && supported host (.families ds fs) q

private theorem seq (a b : Piece) :
    licensed host ds fs (a.seq b) =
      (licensed host ds fs a && licensed host ds fs b) := by
  unfold licensed supported
  simp only [Piece.seq,marked,parse]
  cases parse a.bytes a.code <;> cases parse b.bytes b.code <;>
    simp [supports,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

private theorem branch (a b : Piece) :
    licensed host ds fs (a.branch b) =
      (licensed host ds fs a && licensed host ds fs b) := by
  unfold licensed supported
  simp only [Piece.branch,marked,parse]
  cases parse a.bytes a.code <;> cases parse b.bytes b.code <;>
    simp [supports,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

private theorem elements (l : RecGrow.Layout) (ops : List Instr) :
    licensed host ds fs (Unified.elements l ops) = allowed host (resolve fs l.box l.base) := by
  change (allowed host (resolve fs l.box l.base) &&
    supports host (.families ds fs) (elementOps l.box l.base ops)) = _
  cases h : allowed host (resolve fs l.box l.base) with
  | false => rfl
  | true =>
    induction ops with
    | nil => rfl
    | cons i ops ih =>
      cases i <;> simpa [elementOps,supports,elementAction,covered,Policy.elementInfo,h] using ih

private theorem block_all (ops : List Instr) :
    licensed host ds fs (Piece.block ops) =
      ops.all (fun i => covered host (.families ds fs) (.op i)) := by
  change supports host (.families ds fs) (block ops) = _
  induction ops with
  | nil => rfl
  | cons i ops ih =>
    cases ops with
    | nil => simp [supports,block]
    | cons j l => simp only [block,supports,ih,List.all_cons]

private theorem parallel (t : List Storage.SplitCommute.Tagged) :
    (UnifiedParallel.ops t).all (fun i => covered host (.families ds fs) (.op i)) = true := by
  apply List.all_eq_true.mpr
  intro i hit
  obtain ⟨cmd,h,rfl⟩ := List.mem_map.mp hit
  obtain ⟨tag,_,rfl⟩ := List.mem_map.mp h
  simp only [E.Dep.Flow.Parallel.emit]
  split <;> rfl

private theorem loop (a : Piece) :
    licensed host ds fs a.repeatBody = licensed host ds fs a := by
  simp only [licensed,supported,Piece.repeatBody,marked,parse]
  cases parse a.bytes a.code <;> rfl

private theorem licensed_same (rel : Corresponds a b) :
    licensed host ds fs a = licensed host ds fs b := by
  induction rel with
  | identical => rfl
  | seq _ _ l r => rw [seq,seq,l,r]
  | branch _ _ l r => rw [branch,branch,l,r]
  | loop _ ih => rw [loop,loop,ih]
  | elements => rw [elements,elements]
  | schedule => simp only [block_all,List.all_append,parallel]

def eligible (host : List Key) (ds : List Decl) (fs : List Family) (q : Piece) :=
  licensed host ds fs q && (profile q).any Span.valid

theorem eligible_same (rel : Corresponds a b) :
    eligible host ds fs a = eligible host ds fs b := by
  rw [eligible,eligible,licensed_same rel,profile_same rel]


end SHITalgebra.L1.Metadata.Static
