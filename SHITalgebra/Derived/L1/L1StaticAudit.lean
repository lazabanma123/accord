import SHITalgebra.Derived.L1.L1StaticWalk
import SHITalgebra.Derived.L1.L1StaticSpan

/-! 在声明的清理策略和推断的布局策略下，分别检查同一段窗口代码。 -/
namespace SHITalgebra.L1.Metadata.Static.Physical
open Owner Unified
open Unwind (Piece ByteTree Context)
open E.Capability (Key)

variable {host : List Key} {p : Policy} {f g : E.State} {x y a b q : Piece}
  {ws vs us : Candidates} {w v i j : World} {t : Tree}

def Tracks (p : Policy) (ws : Candidates) (x : Piece) (vs : Candidates) (q : Piece) : Prop :=
  ∃ t, parse x.bytes x.code = some t ∧ walk p ws t = some (vs,q)

theorem tracks_seq : Tracks p ws (a.seq b) vs q ↔
    ∃ ms l r, Tracks p ws a ms l ∧ Tracks p ms b vs r ∧ q = l.seq r := by
  constructor
  · rintro ⟨_,ok,ran⟩
    obtain ⟨u,l,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨z,r,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [walk] at ran
    obtain ⟨⟨ms,c⟩,one,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,d⟩,two,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact ⟨_,_,_,⟨_,l,one⟩,⟨_,r,two⟩,rfl⟩
  · rintro ⟨_,_,_,⟨u,l,one⟩,⟨z,r,two⟩,rfl⟩
    exact ⟨u.seq z,by simp [Piece.seq,parse,l,r],by simp [walk,one,two]⟩

theorem Tracks.unique (l : Tracks p ws x vs a) (r : Tracks p ws x us b) :
    vs = us ∧ a = b := by
  obtain ⟨_,parse,one⟩ := l
  obtain ⟨_,parse',two⟩ := r
  cases parse.symm.trans parse'
  exact Prod.mk.inj (Option.some.inj (one.symm.trans two))

def Pass (host : List Key) (p : Policy) (f : E.State) (ws us : Candidates) (x : Piece) : Prop :=
  ∃ vs q zs r, Tracks p ws x vs q ∧ vs.all List.isEmpty ∧
    E.Member f q.code.resources Frame.start ∧ q.code.needs ⊆ host ∧
    Tracks .infer us q zs r ∧ zs.all List.isEmpty

theorem pass_seq : Pass host p f ws us (a.seq b) ↔
    ∃ g mid q aux r, Tracks p ws a mid q ∧ E.Member f q.code.resources g ∧
      q.code.needs ⊆ host ∧ Tracks .infer us q aux r ∧ Pass host p g mid aux b := by
  constructor
  · rintro ⟨_,_,_,_,run,zero,mem,auth,again,empty⟩
    obtain ⟨_,_,_,l,m,rfl⟩ := tracks_seq.mp run
    obtain ⟨_,_,_,n,o,rfl⟩ := tracks_seq.mp again
    obtain ⟨_,one,two⟩ := E.seq_iff.mp mem
    obtain ⟨al,ar⟩ := List.append_subset.mp auth
    exact ⟨_,_,_,_,_,l,one,al,n,_,_,_,_,m,zero,two,ar,o,empty⟩
  · rintro ⟨_,_,_,_,_,l,one,al,n,_,_,_,_,m,zero,two,ar,o,empty⟩
    exact ⟨_,_,_,_,tracks_seq.mpr ⟨_,_,_,l,m,rfl⟩,zero,E.seq_iff.mpr ⟨_,one,two⟩,
      List.append_subset.mpr ⟨al,ar⟩,tracks_seq.mpr ⟨_,_,_,n,o,rfl⟩,empty⟩

theorem tracks_branch : Tracks p ws (a.branch b) vs q ↔
    ∃ ls rs l r, Tracks p ws a ls l ∧ Tracks p ws b rs r ∧ vs = union ls rs ∧ q = l.branch r := by
  constructor
  · rintro ⟨_,ok,ran⟩
    obtain ⟨_,l,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,r,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [walk] at ran
    obtain ⟨⟨_,_⟩,one,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,_⟩,two,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact ⟨_,_,_,_,⟨_,l,one⟩,⟨_,r,two⟩,rfl,rfl⟩
  · rintro ⟨_,_,_,_,⟨u,l,one⟩,⟨z,r,two⟩,rfl,rfl⟩
    exact ⟨u.branch z,by simp [Piece.branch,parse,l,r],by simp [walk,one,two]⟩

private theorem empty_union {ls rs : Candidates} :
    (union ls rs).all List.isEmpty = true ↔ ls.all List.isEmpty ∧ rs.all List.isEmpty := by
  simp only [List.all_eq_true,mem_union]
  grind

-- 两臂各自完成交接与清理。两轮检查都必须覆盖并集里的每个候选。
theorem pass_branch : Pass host p f ws us (a.branch b) ↔
    Pass host p f ws us a ∧ Pass host p f ws us b := by
  constructor
  · rintro ⟨_,_,_,_,run,zero,mem,auth,again,empty⟩
    obtain ⟨_,_,_,_,l,m,rfl,rfl⟩ := tracks_branch.mp run
    obtain ⟨_,_,_,_,n,o,rfl,rfl⟩ := tracks_branch.mp again
    obtain ⟨one,two⟩ := E.branch_iff.mp mem
    obtain ⟨al,ar⟩ := List.append_subset.mp auth
    obtain ⟨zl,zr⟩ := empty_union.mp zero
    obtain ⟨el,er⟩ := empty_union.mp empty
    exact ⟨⟨_,_,_,_,l,zl,one,al,n,el⟩,⟨_,_,_,_,m,zr,two,ar,o,er⟩⟩
  · rintro ⟨⟨_,_,_,_,l,zl,one,al,n,el⟩,⟨_,_,_,_,m,zr,two,ar,o,er⟩⟩
    exact ⟨_,_,_,_,tracks_branch.mpr ⟨_,_,_,_,l,m,rfl,rfl⟩,empty_union.mpr ⟨zl,zr⟩,
      E.branch_iff.mpr ⟨one,two⟩,List.append_subset.mpr ⟨al,ar⟩,
      tracks_branch.mpr ⟨_,_,_,_,n,o,rfl,rfl⟩,empty_union.mpr ⟨el,er⟩⟩

theorem finished : Tracks p [[]] a vs q → vs.all List.isEmpty → assemble p a = some q := by
  rintro ⟨t,ok,run⟩ empty
  exact Option.bind_eq_some_iff.mpr ⟨_,ok,Option.bind_eq_some_iff.mpr ⟨_,run,by
    dsimp only; rw [empty]; rfl⟩⟩

theorem from_assembly (ok : assemble p a = some q) :
    ∃ vs, Tracks p [[]] a vs q ∧ vs.all List.isEmpty := by
  obtain ⟨t,parsed,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨vs,_⟩,ran,tail⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact ⟨_,⟨_,parsed,ran⟩,by simpa [guard] using gate⟩

def audit (host : List Key) (p : Policy) (x : Piece) : Bool :=
  (attachPolicy host p x).any fun r => (assemble .infer r).isSome

theorem audited : audit host p x = true ↔ Pass host p Frame.start [[]] [[]] x := by
  unfold audit attachPolicy
  constructor
  · intro h
    obtain ⟨_,pass,next⟩ := (Option.any_eq_true ..).mp h
    obtain ⟨q,added,more⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨plan,check,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,run,zero⟩ := from_assembly added
    obtain ⟨_,got⟩ := Option.isSome_iff_exists.mp next
    obtain ⟨_,second,empty⟩ := from_assembly got
    obtain ⟨built,auth⟩ := E.Capability.checked.mp check
    exact ⟨_,_,_,_,run,zero,⟨_,E.Program.check_iff.mp built⟩,fun {_} m => auth _ m,second,empty⟩
  · rintro ⟨_,c,_,_,l,one,⟨plan,built⟩,auth,r,two⟩
    have check : E.Capability.check host c.code = some plan := E.Capability.checked.mpr ⟨E.Program.check_iff.mpr built,fun _ m => auth m⟩
    exact (Option.any_eq_true ..).mpr ⟨_,Option.bind_eq_some_iff.mpr ⟨_,finished l one,
      Option.bind_eq_some_iff.mpr ⟨_,check,rfl⟩⟩,Option.isSome_iff_exists.mpr ⟨_,finished r two⟩⟩

end SHITalgebra.L1.Metadata.Static.Physical
