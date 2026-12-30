import Accord.Proof.ReturnReceivers
import Accord.Proof.ReturnStatus
import Accord.Proof.ReturnRoot

/-! 归还的起点。新建的活槽和已移交的槽只能出现在可写来源中。
    旧绑定在写回前仍留在调用者帧里，但不占接管名额。 -/
namespace Accord.Run.Entry.Transfer
open Access Lower ExitPorts NameBalance

variable {a b : Frame} {args : ArgsList} {dest : List Nat}
    {target output : Option Nat} {fields : Option ReturnCheck.Fields} {cross : Bool}

structure Basis (a b : Frame) (args : ArgsList) (dest : List Nat) : Prop where
  recv : Receivers args dest
  sources : Sources a b args
  old : ∀ ⦃s x⦄, Due a args s → a.env x = some s → Held args x

theorem Basis.start (h : Basis a b args dest) {out : Frame} {output : Option Nat}
    (pending : Pending b (Waiting args 0 b output) [0] b.vacant) (env : out.env = a.env) :
    Places a b args out args (Waiting args 0 b output) dest := by
  have impossible {s x} (d : Due a args s) (g : Given out args s x) : False :=
    g.2 (h.old d (env ▸ g.1))
  refine ⟨fun _ _ d g => (impossible d g).elim,?_,fun _ _ _ d g _ => (impossible d g).elim⟩
  intro s i d atI no
  have zero : i = 0 := by
    simpa using (pending.visible (i := i) (by simp [atI])).resolve_right no
  have nonzero := h.sources.writable d atI
  simp [zero,canExport] at nonzero

theorem Basis.step {i x xs m s} (h : Basis a b args dest) (atI : b.env (i+1) = some s)
    (due : Due a args s) (hit : args[i]? = some (m,x))
    (tail : args.drop i = (m,x)::xs) (give : ExitPorts.returned m) :
    x ∉ dest ∧ ¬Held xs x := by
  have write := (Bool.and_eq_true_iff.mp (h.sources.writable due atI)).2
  have notShared := (Access.param hit).mp write
  have mode : m = .owned := by cases m <;> first | rfl | contradiction
  subst m
  exact ⟨h.recv.retained (List.mem_of_getElem? hit),h.recv.remaining tail⟩

private theorem right {ms : List Passing} {s x : Nat} (valid : Valid ms a)
    (permit : Permit ms args target fields) (d : Due a args s) (named : a.env x = some s) :
    ∃ m, (m,x) ∈ args ∧ m.heap ∧ m.exclusive := by
  rcases d with ⟨m,y,mem,hp,ex,nameY⟩|none
  · have e := valid.unique ((permit.arg mem).2 ex) nameY named
    subst y
    exact ⟨m,mem,hp,ex⟩
  have live := valid.live named
  rw [none] at live
  contradiction

theorem basis {ms : List Passing} (valid : Valid ms a)
    (permit : Permit ms args target fields)
    (recv : Receivers args dest) (ok : Status a b args output target fields)
    (final : Valid (args.map Prod.fst) b)
    (base : cross → a.env 0 = some 0) (root : cross → b.env 0 = some 0)
    (exactNames : Exact args output cross b) (nonzero : 0 ∉ claims args output b) :
    Basis a b args dest := by
  refine ⟨recv,⟨final,?_⟩,?_⟩
  · intro i s due atI
    cases i with
    | zero =>
      have shared : cross := by
        cases cross
        · have none := exactNames.counts 0
          rw [List.count_eq_zero_of_not_mem nonzero] at none
          rw [(count_zero (show count b 0 = 0 from none)).1] at atI
          contradiction
        rfl
      rw [root shared] at atI
      cases atI
      obtain ⟨m,mem,hp,_⟩ := right valid permit due (base shared)
      exact ((permit.arg mem).1 hp rfl).elim
    | succ i =>
      change canWrite (args.map Prod.fst) (i+1) = true
      cases w : canWrite (args.map Prod.fst) (i+1)
      · have eq := (Access.readonly w).2
        rw [Nat.add_sub_cancel,List.getElem?_map] at eq
        obtain ⟨⟨m,x⟩,hit,e⟩ := Option.map_eq_some_iff.mp eq
        change m = Passing.shared at e
        subst m
        obtain ⟨m,mem,hp,ex⟩ := right valid permit due ((ok.shared hit).symm.trans atI)
        exact (recv.disjoint (List.mem_of_getElem? hit) mem hp ex).elim
      rfl
  intro s x d atX
  obtain ⟨m,mem,hp,_⟩ := right valid permit d atX
  exact ⟨m,mem,hp⟩

end Accord.Run.Entry.Transfer
