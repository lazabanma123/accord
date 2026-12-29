import SHITalgebra.Derived.L1.L1StaticEligibility

/-! 含窗口的程序中，整槽回边在两次遍历里都必须交回入口表。 -/
namespace SHITalgebra.L1.Metadata.Static.Physical
open Owner Unified
open Unwind (Piece Context ByteTree)
open E.Capability (Key Code)

variable {host : List Key} {ds : List Decl} {fs : List Family} {p : Policy}
  {a b x y : Piece} {f g : E.State} {w i : World} {t : Tree}

def flat : Code → Bool
  | .seq a b => flat a && flat b
  | .branch .. | .loop .. => false
  | _ => true

def cycles (host : List Key) (ds : List Decl) (fs : List Family) : ByteTree → Code → Bool
  | .seq l r, .seq a b | .branch l r, .branch a b =>
    cycles host ds fs l a && cycles host ds fs r b
  | .loop b, .loop c =>
    flat c && marked host fs b && (parse b c).any fun t =>
      supports host (.families ds fs) t && (bounds b t).loop.valid
  | _, _ => true

abbrev Clear (host : List Key) (ds : List Decl) (fs : List Family) (q : Piece) :=
  cycles host ds fs q.bytes q.code

theorem clear_loop (q : Piece) : Clear host ds fs q.repeatBody =
    (flat q.code && eligible host ds fs q.repeatBody) := by
  simp only [Clear,cycles,eligible,licensed,supported,profile,Piece.repeatBody,marked,parse]
  cases parse q.bytes q.code <;> simp [bounds,supports,Bool.and_assoc]

private theorem flat_same (rel : Corresponds a b) : flat a.code = flat b.code := by
  induction rel <;> simp_all [Piece.seq,Piece.branch,Piece.repeatBody,elements,Piece.block,flat]

theorem cycles_same (rel : Corresponds a b) :
    Clear host ds fs a = Clear host ds fs b := by
  induction rel with
  | identical | elements | schedule => rfl
  | seq _ _ l r | branch _ _ l r => simp only [Clear,Piece.seq,Piece.branch,cycles] at *; rw [l,r]
  | loop h => rw [clear_loop,clear_loop,flat_same h,eligible_same (.loop h)]

private theorem linear_block (xs : List Instr)
    (h : supports host p (block xs)) : Linear host p (block xs) := by
  have atom (a : Action) (ok : covered host p a) : Permit host p a := by
    cases a with
    | op op =>
      cases op with
      | create x s n =>
        intro d key
        change allowed host (p.lookup x s) at ok
        simp [key,allowed] at ok
        exact ok.2
      | _ => exact ok
    | _ => exact ok
  induction xs with
  | nil => exact rfl
  | cons a xs ih =>
    cases xs with
    | nil => exact atom _ h
    | cons b zs =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨atom _ l,ih r⟩

private theorem linear_of_flat {c : Code} {u : ByteTree} (h : flat c)
    (parseOk : parse u c = some t) (ok : supports host p t) : Linear host p t := by
  induction c generalizing u t with
  | seq a b ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    cases u <;> try contradiction
    all_goals
      obtain ⟨_,one,more⟩ := Option.bind_eq_some_iff.mp parseOk
      obtain ⟨_,two,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨ih l one ha,jh r two hb⟩
  | resource res =>
    cases res <;> try contradiction
    rename_i xs
    cases u with
    | empty => cases parseOk; exact linear_block xs ok
    | elements box base =>
      cases parseOk
      clear h
      induction xs with
      | nil => exact rfl
      | cons a xs ih =>
        obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
        exact ⟨by cases a <;> exact l,ih r⟩
    | window => cases xs <;> cases parseOk <;> contradiction
    | _ => contradiction
  | request => cases u <;> cases parseOk; exact ok
  | _ => contradiction

private theorem repeat_tracks {q : Piece} (hit : Tracks p [w] a [w] q) :
    Tracks p [w] a.repeatBody [w] q.repeatBody := by
  obtain ⟨tree,one,two⟩ := hit
  exact ⟨.loop tree,by simp [Piece.repeatBody,parse,one],by simp [walk,two]⟩

theorem cycle_pass (mem : E.Member f a.code.resources f)
    (ok : Clear host ds fs a.repeatBody) (fit : Fits host f.env w) (aux : Fits host f.env i) :
    Pass host (.families ds fs) f [w] [i] (a.repeatBody.seq x) ↔
      Pass host (.families ds fs) f [w] [i] x := by
  simp only [Clear,Piece.repeatBody,cycles,Bool.and_eq_true] at ok
  obtain ⟨⟨line,_⟩,h⟩ := ok
  obtain ⟨t,tree,cond⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨grant,valid⟩ := Bool.and_eq_true_iff.mp cond
  have ord := (conservative a.bytes t).ordered (Bool.and_eq_true_iff.mp valid).2
  have ty := parsed tree mem grant
  obtain ⟨_,_,ran,_⟩ := walked fit grant ty
    ((conservative a.bytes t).valid (Bool.and_eq_true_iff.mp valid).1) (fun _ _ => id)
  obtain ⟨v,j,_,rfl,last,e,good,again,final,d⟩ :=
    straight fit aux (linear_of_flat line tree grant) ty ran
  cases e.restore ord fit last
  cases d.restore ord aux final
  exact prepend (repeat_tracks (a := a) ⟨_,tree,ran⟩)
    ⟨E.loop_iff.mpr ⟨rfl,good.member⟩,good.auth,good.plain⟩ (repeat_tracks again)

end SHITalgebra.L1.Metadata.Static.Physical
