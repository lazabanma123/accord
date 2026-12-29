import SHITalgebra.Core.E.DepFlow

/-! 分支合并与共同后段的检查。只比较资源义务，不合并运行时堆。 -/
namespace SHITalgebra.E.Dep.Flow
open Owner
open Creation (History)
open Renew (Cursor Cmd)

-- 若两侧都成功，汇合也成功且出口保持指定关系。任一侧失败，汇合也失败。
def Both {α : Type} (P : α → α → α → Prop) : Option α → Option α → Option α → Prop
  | some s, some l, some r => P s l r
  | none, none, _ | none, _, none => True
  | _, _, _ => False

theorem Both.accepts {α : Type} {P : α → α → α → Prop} {s l r : Option α}
    (h : Both P s l r) : s.isSome = (l.isSome && r.isSome) := by
  cases s <;> cases l <;> cases r <;> simp [Both] at *

private theorem Both.bind {α β : Type} {P : α → α → α → Prop} {Q : β → β → β → Prop}
    {s l r : Option α} {f g k : α → Option β} (h : Both P s l r)
    (next : ∀ a b c, P a b c → Both Q (f a) (g b) (k c)) :
    Both Q (s.bind f) (l.bind g) (r.bind k) := by
  cases s <;> cases l <;> cases r <;> simp [Both] at h ⊢
  · rename_i a; cases g a <;> exact True.intro
  · exact next _ _ _ h

structure Books (s l r : History) : Prop where
  edge : ∀ e, e ∈ s.links ↔ e ∈ l.links ∨ e ∈ r.links
  provider : ∀ p, p ∈ s.allocators ↔ p ∈ l.allocators ∧ p ∈ r.allocators

structure Joined (s l r : Cursor) : Prop where
  left : s.frame = l.frame
  right : s.frame = r.frame
  books : Books s.book l.book r.book

variable {s l r : Cursor}

theorem joined (eq : l.frame = r.frame) : Joined (join l r) l r :=
  ⟨rfl,eq,fun ⟨_,_⟩ => links_iff,fun _ => providers_iff⟩

-- 调用返回时先按共同帧去掉局部记录，再与普通分支共用同一结论。
def atExit (f : State) (a : History) : Cursor :=
  ⟨f,(a.retain f.table).links,(a.retain f.table).allocators⟩

theorem merged (f : State) (a b : History) :
    Joined (Renew.merge f a b) (atExit f a) (atExit f b) := by
  refine ⟨rfl,rfl,⟨fun ⟨c,p⟩ => ?_,fun p => ?_⟩⟩
  · simp only [Cursor.book,Renew.merge,Join.retained,atExit,History.retain,List.mem_filter]; grind
  · simp only [Cursor.book,Renew.provider_iff,atExit,History.retain,List.mem_filter]; grind

private theorem Books.add {a b c : History} (h : Books a b c)
    (x : Slot) (kind : Creation.Kind) (p : Option Slot) :
    Books (a.add x kind p) (b.add x kind p) (c.add x kind p) := by
  constructor
  · intro e
    cases p <;> simp [History.add,h.edge] <;> grind
  · intro y
    cases kind <;> simp [History.add,h.provider] <;> grind

private theorem Joined.record (h : Joined s l r) (i : Cmd) :
    Both Books (Renew.record s i) (Renew.record l i) (Renew.record r i) := by
  cases i with
  | free => exact h.books
  | event e =>
    cases e with
    | move | read | write => exact h.books
    | root => exact h.books.add _ _ none
    | alloc x c n kind y =>
      simp only [Renew.record,History.record,← h.left,← h.right]
      cases s.frame.env y with
      | none => exact True.intro
      | some p =>
        by_cases lp : p ∈ l.book.allocators <;> by_cases rp : p ∈ r.book.allocators <;>
          simp [h.books.provider,lp,rp,Both]
        exact h.books.add _ _ _

private theorem Books.valid {a b c : History} (h : Books a b c) (t : Table) :
    Bundle.valid a.links t = true ↔
      Bundle.valid b.links t = true ∧ Bundle.valid c.links t = true := by
  simp only [Bundle.valid_iff,Bundle.Valid,h.edge]
  grind

private theorem Books.finish {a b c : History} (h : Books a b c) (f : State) :
    Joined (atExit f a) (atExit f b) (atExit f c) := by
  refine ⟨rfl,rfl,⟨fun e => ?_,fun p => ?_⟩⟩
  · simp only [Cursor.book,atExit,History.retain,List.mem_filter,h.edge]; grind
  · simp only [Cursor.book,atExit,History.retain,List.mem_filter,h.provider]; grind

theorem Joined.step (h : Joined s l r) (i : Cmd) :
    Both Joined (Renew.step s i) (Renew.step l i) (Renew.step r i) := by
  unfold Renew.step
  apply (h.record i).bind
  intro a b c books
  rw [← h.left,← h.right]
  cases s.frame.advance [i.instr] with
  | none => exact True.intro
  | some f =>
    by_cases lb : Bundle.valid b.links f.table = true <;>
      by_cases rc : Bundle.valid c.links f.table = true <;>
        simp [guard,books.valid,lb,rc,Both] <;> try exact True.intro
    exact books.finish f

theorem Joined.run (h : Joined s l r) (xs : List Cmd) :
    Both Joined (Renew.run s xs) (Renew.run l xs) (Renew.run r xs) := by
  induction xs generalizing s l r with
  | nil => exact h
  | cons i xs ih => exact (h.step i).bind fun _ _ _ mid => ih mid

-- 共同后段里另一次分支汇合，可以按行或按列处理这四个出口。
theorem Joined.join {t a b : Cursor} (h : Joined s l r) (g : Joined t a b) :
    Joined (Flow.join s t) (Flow.join l a) (Flow.join r b) := by
  refine ⟨h.left,h.right,⟨fun ⟨x,y⟩ => ?_,fun x => ?_⟩⟩
  · have one := h.books.edge (x,y)
    have two := g.books.edge (x,y)
    simp only [Cursor.book,links_iff] at one two ⊢
    grind
  · have one := h.books.provider x
    have two := g.books.provider x
    simp only [Cursor.book,providers_iff] at one two ⊢
    grind

-- 回边另有入口与出口的相等检查。先给出没有回边的精确结论。
def loopFree : Code → Prop
  | .block _ => True
  | .seq a b | .branch a b => loopFree a ∧ loopFree b
  | .loop _ => False

theorem Joined.build (h : Joined s l r) {p : Code} (noLoop : loopFree p) :
    Both Joined (Flow.build s p) (Flow.build l p) (Flow.build r p) := by
  induction p generalizing s l r with
  | block ops => exact h.run ops
  | seq a b ih jh =>
    exact (ih h noLoop.1).bind fun _ _ _ mid => jh mid noLoop.2
  | branch a b ih jh =>
    simp only [Flow.build]
    apply (ih h noLoop.1).bind
    intro m u v first
    apply (jh h noLoop.2).bind
    intro n w z second
    rw [← first.left,← first.right,← second.left,← second.right]
    split
    · exact first.join second
    · exact True.intro
  | loop => contradiction

theorem join_accepts (eq : l.frame = r.frame) {p : Code} (noLoop : loopFree p) :
    (build (join l r) p).isSome = ((build l p).isSome && (build r p).isSome) :=
  ((joined eq).build noLoop).accepts

theorem merge_accepts (f : State) (a b : History) (xs : List Cmd) :
    (Renew.run (Renew.merge f a b) xs).isSome =
      ((Renew.run (atExit f a) xs).isSome && (Renew.run (atExit f b) xs).isSome) :=
  ((merged f a b).run xs).accepts

theorem Balanced.refl (s : Cursor) : Balanced s s :=
  ⟨rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem Joined.balanced {t a b : Cursor} (h : Joined s l r) (g : Joined t a b)
    (left : Balanced l a) (right : Balanced r b) : Balanced s t := by
  refine ⟨h.left.trans (left.1.trans g.left.symm),fun e => ?_,fun p => ?_⟩
  · exact (h.books.edge e).trans ((or_congr (left.2.1 e) (right.2.1 e)).trans
      (g.books.edge e).symm)
  · exact (h.books.provider p).trans ((and_congr (left.2.2 p) (right.2.2 p)).trans
      (g.books.provider p).symm)

-- 即使后段有循环，只要两边都能通过，汇合后也能通过。
theorem Joined.forward (h : Joined s l r) (ok : Renew.OK s)
    (left : Renew.OK l) (right : Renew.OK r) {p : Code} {a b : Cursor}
    (one : Flow.build l p = some a) (two : Flow.build r p = some b) :
    ∃ t, Flow.build s p = some t ∧ Joined t a b := by
  induction p generalizing s l r a b with
  | block ops =>
    have both := h.run ops
    simp only [Flow.build] at one two ⊢
    rw [one,two] at both
    cases found : Renew.run s ops with
    | none => rw [found] at both; contradiction
    | some t => rw [found] at both; exact ⟨t,rfl,both⟩
  | seq p q ih jh =>
    obtain ⟨m,first,last⟩ := seq_iff.mp one
    obtain ⟨n,first',last'⟩ := seq_iff.mp two
    obtain ⟨t,enter,mid⟩ := ih h ok left right first first'
    obtain ⟨z,exit,out⟩ := jh mid (verified ok enter).1 (verified left first).1
      (verified right first').1 last last'
    exact ⟨z,seq_iff.mpr ⟨t,enter,exit⟩,out⟩
  | branch p q ih jh =>
    obtain ⟨m,n,first,last,eq,rfl⟩ := (branch_iff left).mp one
    obtain ⟨u,v,first',last',_,rfl⟩ := (branch_iff right).mp two
    obtain ⟨t,yes,yesOut⟩ := ih h ok left right first first'
    obtain ⟨z,no,noOut⟩ := jh h ok left right last last'
    have frames := yesOut.left.trans (eq.trans noOut.left.symm)
    exact ⟨_,(branch_iff ok).mpr ⟨t,z,yes,no,frames,rfl⟩,yesOut.join noOut⟩
  | loop p ih =>
    obtain ⟨rfl,m,first,balance⟩ := (loop_iff left).mp one
    obtain ⟨rfl,n,second,balance'⟩ := (loop_iff right).mp two
    obtain ⟨t,body,out⟩ := ih h ok left right first second
    exact ⟨s,(loop_iff ok).mpr ⟨rfl,t,body,h.balanced out balance balance'⟩,h⟩

theorem join_forward (left : Renew.OK l) (right : Renew.OK r) (eq : l.frame = r.frame)
    {p : Code} {a b : Cursor} (one : build l p = some a) (two : build r p = some b) :
    ∃ t, build (join l r) p = some t ∧ Balanced t (join a b) := by
  obtain ⟨t,pass,h⟩ := (joined eq).forward (join_ok left right eq) left right one two
  exact ⟨t,pass,h.balanced (joined (h.left.symm.trans h.right)) (.refl _) (.refl _)⟩

end SHITalgebra.E.Dep.Flow
