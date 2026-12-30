import Accord.Proof.ReturnClaims

/-! 核对物理槽在归还期间占用的名字。尚未处理的堆实参仍保留旧值，
    不能拿旧值与已经交还的列比较唯一性。 -/
namespace Accord.Run.Entry.Transfer
open Access NameBalance Lower SHITalgebra

abbrev ArgsList := List Input.Arg

def Due (a : Frame) (args : ArgsList) (s : Nat) :=
  Return.Handed a args s ∨ a.heap.data s = none

def Held (xs : ArgsList) (x : Nat) := ∃ m, (m,x) ∈ xs ∧ m.heap

def Given (out : Frame) (xs : ArgsList) (s x : Nat) :=
  out.env x = some s ∧ ¬ Held xs x

structure Places (a b : Frame) (args : ArgsList) (out : Frame)
    (xs : ArgsList) (todo dest : List Nat) : Prop where
  link : ∀ ⦃s x⦄, Due a args s → Given out xs s x →
    x < out.width ∧ x ∉ dest ∧ ∃ i, b.env i = some s ∧ i ∉ todo
  exact : ∀ ⦃s i⦄, Due a args s → b.env i = some s → i ∉ todo →
    ∃ x, Given out xs s x
  unique : ∀ ⦃s x y⦄, Due a args s → Given out xs s x → Given out xs s y → x = y

structure Sources (a b : Frame) (args : ArgsList) : Prop where
  valid : Valid (args.map Prod.fst) b
  writable : ∀ ⦃i s⦄, Due a args s → b.env i = some s → canExport (args.map Prod.fst) i

variable {a b out next : Frame} {args xs ys : ArgsList} {todo dest left : List Nat} {s x y i : Nat}

theorem Sources.unique (h : Sources a b args) (due : Due a args s) (atI : b.env i = some s)
    (atX : b.env x = some s) : i = x :=
  h.valid.unique (Bool.and_eq_true_iff.mp (h.writable due atI)).2 atI atX

theorem Places.same (h : Places a b args out xs todo dest) (wide : out.width ≤ next.width)
    (eq : ∀ s x, Given next ys s x ↔ Given out xs s x) :
    Places a b args next ys todo dest := by
  refine ⟨?_,?_,fun _ _ _ d u v => h.unique d ((eq _ _).mp u) ((eq _ _).mp v)⟩
  · intro s x due atX
    obtain ⟨lt,no,cell⟩ := h.link due ((eq _ _).mp atX)
    exact ⟨Nat.lt_of_lt_of_le lt wide,no,cell⟩
  intro s i due atI done
  obtain ⟨x,got⟩ := h.exact due atI done
  exact ⟨x,(eq _ _).mpr got⟩

/-- 每次交接只处理一对名字。尚未交接的来源不能与之前写回的槽重叠。
    允许空列，允许共享读重复写回原槽。 -/
theorem Places.send (h : Places a b args out xs (i::todo) dest) (src : Sources a b args)
    (wide : out.width ≤ next.width) (sub : ∀ z ∈ left, z ∈ dest)
    (save : ∀ ⦃s z⦄, Due a args s → Given out xs s z → Given next ys s z)
    (add : ∀ ⦃s z⦄, Due a args s → Given next ys s z →
      Given out xs s z ∨ z = x ∧ b.env i = some s ∧ x < next.width ∧ x ∉ left ∧ i ∉ todo)
    (hit : ∀ ⦃s⦄, Due a args s → b.env i = some s → Given next ys s x) :
    Places a b args next ys todo left := by
  have no {s z} (due : Due a args s) (old : Given out xs s z) (atI : b.env i = some s) : False := by
    obtain ⟨j,atJ,done⟩ := (h.link due old).2.2
    exact done (List.mem_cons.mpr (.inl (src.unique due atJ atI)))
  constructor
  · intro s y due atY
    rcases add due atY with prior|⟨rfl,atI,lt,free,done⟩
    · obtain ⟨lt,free,j,atJ,done⟩ := h.link due prior
      exact ⟨Nat.lt_of_lt_of_le lt wide,fun hit => free (sub _ hit),j,atJ,
        fun m => done (.tail _ m)⟩
    exact ⟨lt,free,i,atI,done⟩
  · intro s j due atJ done
    by_cases e : j = i
    · subst j; exact ⟨x,hit due atJ⟩
    obtain ⟨z,prior⟩ := h.exact due atJ (by simp [e,done])
    exact ⟨_,save due prior⟩
  intro s z w due atZ atW
  rcases add due atZ with old|⟨ez,atI,_⟩ <;> rcases add due atW with kept|⟨ew,atJ,_⟩
  · exact h.unique due old kept
  · exact (no due old atJ).elim
  · exact (no due kept atI).elim
  · exact ez.trans ew.symm

private theorem held_cons {m : Passing} (heap : m.heap) :
    Held ((m,x)::xs) y ↔ y = x ∨ Held xs y := by
  simp [Held,List.mem_cons,or_and_right,exists_or,and_assoc,heap]

theorem Places.scalar {m : Passing} (h : Places a b args out ((m,x)::xs) todo dest)
    (val : ¬ m.heap) (names : next.env = out.env) (width : next.width = out.width) :
    Places a b args next xs todo dest := by
  apply h.same (Nat.le_of_eq width.symm)
  simp [Given,Held,List.mem_cons,or_and_right,exists_or,names,val]

theorem Places.taken (h : Places a b args out ((.taken,x)::xs) todo dest)
    (names : next.env = put out.env x none) (width : next.width = out.width) :
    Places a b args next xs todo dest := by
  apply h.same (Nat.le_of_eq width.symm)
  intro s z
  rw [Given,Given,held_cons rfl,names]
  by_cases eq : z = x <;> simp [put,eq]

theorem Places.argument {m : Passing} (h : Places a b args out ((m,x)::xs) (i::todo) dest)
    (src : Sources a b args) (heap : m.heap) (distinct : i ∉ todo)
    (names : next.env = put out.env x (b.env i)) (wide : out.width ≤ next.width)
    (free : ∀ ⦃s⦄, Due a args s → b.env i = some s →
       x < next.width ∧ x ∉ dest ∧ ¬ Held xs x) :
    Places a b args next xs todo dest := by
  apply h.send (x := x) src wide (fun _ m => m)
  · intro s z _ prior
    unfold Given at prior ⊢
    rw [held_cons heap,not_or] at prior
    exact ⟨by rw [names]; simpa [put,prior.2.1] using prior.1,prior.2.2⟩
  · intro s z due fresh
    unfold Given at fresh
    rw [names] at fresh
    by_cases e : z = x
    · subst z
      have found : b.env i = some s := by simpa [put] using fresh.1
      obtain ⟨lt,ready,_⟩ := free due found
      exact .inr ⟨rfl,found,lt,ready,distinct⟩
    exact .inl ⟨by simpa [put,e] using fresh.1,by rw [held_cons heap]; simp [e,fresh.2]⟩
  intro s due name
  exact ⟨by simp [names,put,name],(free due name).2.2⟩

theorem Places.field (h : Places a b args out [] (i::todo) (x::dest))
    (src : Sources a b args) (distinct : i ∉ todo) (fresh : x ∉ dest)
    (wide : out.width ≤ next.width)
    (store : (next.env = out.env ∧ b.env i = none) ∨
      (next.env = put out.env x (b.env i) ∧ x < next.width)) :
    Places a b args next [] todo dest := by
  apply h.send (x := x) src wide (fun _ m => .tail _ m)
  · intro s z due prior
    have ne : z ≠ x := fun e => (h.link due prior).2.1 (List.mem_cons.mpr (.inl e))
    rcases store with ⟨same,_⟩|⟨set,_⟩
    · exact ⟨by rw [same]; exact prior.1,prior.2⟩
    exact ⟨by rw [set]; simpa [put,ne] using prior.1,prior.2⟩
  · intro s z _ active
    rcases store with ⟨same,_⟩|⟨set,lt⟩
    · exact .inl ⟨by rw [←same]; exact active.1,active.2⟩
    have atZ := active.1
    rw [set] at atZ
    by_cases eq : z = x
    · exact .inr ⟨eq,by simpa [eq,put] using atZ,lt,fresh,distinct⟩
    exact .inl ⟨by simpa [put,eq] using atZ,active.2⟩
  intro s _ name
  rcases store with ⟨_,dead⟩|⟨set,_⟩
  · rw [dead] at name; contradiction
  exact ⟨by simp [set,put,name],by simp [Held]⟩

end Accord.Run.Entry.Transfer
