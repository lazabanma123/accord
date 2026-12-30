import Accord.Proof.BufferBalance
import Accord.Proof.StepSite

/-! 调用的资源前提取自已有 E 回放。按序消费参数再接收返回值，
    因而允许 f(x) 的返回值重新占用刚移交的 x。 -/
namespace Accord.NameBalance
open SHITalgebra Projection Run

/-- 调用摘要只产生读、写、撤销、接收四种动作。 -/
def requiresName : Owner.Instr → Option (Nat × Int)
  | .create x .. => some (x,0)
  | .read x | .write x _ | .free x => some (x,1)
  | .move .. => none

def touches (xs : List Owner.Instr) (i : Nat) :=
  ∃ op ∈ xs, ∃ n, requiresName op = some (i,n)

/-- 参数、接收名只在本次实际使用时需要对上。其他端口可以暂时在帧外。 -/
def Aligned (f : Frame) (a : Replay.Cursor) (xs : List Owner.Instr) :=
  ∀ i, touches xs i → count f i = mark a.frame.env i

def Needs (f : Frame) (xs : List Owner.Instr) :=
  ∀ pre op rest, xs = pre ++ op :: rest → ∀ x n, requiresName op = some (x,n) →
    count f x + net x pre = n

variable {a b : Replay.Cursor} {f g : Frame} {xs ys : List Owner.Instr}

private theorem head {op x n} (ran : Replay.run a (op :: xs) = some (b,ys))
    (want : requiresName op = some (x,n)) : mark a.frame.env x = n := by
  rw [Replay.run] at ran
  obtain ⟨_,next,_⟩ := Option.bind_eq_some_iff.mp ran
  have ok := Owner.Frame.advance_iff.mp next
  unfold Owner.evalWith at ok
  obtain ⟨⟨_,_⟩,lo,_⟩ := Option.bind_eq_some_iff.mp ok
  cases op <;> simp [requiresName] at want
  all_goals
    rw [← want.2]
    rw [want.1] at lo
    cases h : a.frame.env x <;> simp [Replay.select,Owner.lower,Owner.resolve,h,mark] at lo ⊢

theorem needs {vs} (ran : Replay.run a xs = some (b,vs))
    (agree : Aligned f a xs) : Needs f (xs.map Replay.eraseHint) := by
  intro pre op rest eq i n req
  obtain ⟨u,v,rfl,p,q⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨headOp,tail,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp q
  have want : requiresName headOp = some (i,n) := by cases headOp <;> exact req
  obtain ⟨_,_,_,first,last,_⟩ := Replay.cut ran
  rw [agree i ⟨headOp,by simp,n,want⟩,← p,erase_net,← replay first]
  exact head last want

theorem Needs.left (need : Needs f (xs ++ ys)) : Needs f xs := by
  rintro pre op rest rfl
  exact need pre op (rest ++ ys) (by simp)

theorem Needs.right (need : Needs f (xs ++ ys)) (done : Steps f g xs) : Needs g ys := by
  rintro pre op rest rfl i n want
  rw [done,Int.add_assoc,← net_append]
  exact need (xs ++ pre) op rest (by simp) i n want

theorem Needs.first {op i n} (need : Needs f (op :: xs)) (want : requiresName op = some (i,n)) :
    count f i = n := by simpa [net] using need [] op xs rfl i n want

theorem net_births (ids : List Nat) (i : Nat) :
    net i (ids.map born) = ids.count i := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,net_cons,ih,vacant_add]
    exact Int.add_comm _ _

theorem Needs.receivers {ids : List Nat} (need : Needs f (ids.map born)) :
    ids.Nodup ∧ ∀ x ∈ ids, count f x = 0 := by
  have empty (pre : List Nat) (x : Nat) (post : List Nat) (eq : ids = pre ++ x :: post) :
      count f x = 0 ∧ x ∉ pre := by
    have hit := need (pre.map born) (born x) (post.map born) (by simp [eq]) x 0 rfl
    rw [net_births] at hit
    have pos : 0 ≤ count f x := by unfold count mark; split <;> omega
    exact ⟨by omega,List.count_eq_zero.mp (by omega)⟩
  constructor
  · suffices ∀ pre tail, ids = pre ++ tail → tail.Nodup from this [] ids rfl
    intro pre tail
    induction tail generalizing pre with
    | nil => simp
    | cons x xs ih =>
      intro eq
      refine List.nodup_cons.mpr ⟨?_,ih (pre ++ [x]) (by simp [eq])⟩
      intro mem
      obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
      exact (empty (pre ++ x :: l) x r (by simp [eq])).2 (by simp)
  · intro x mem
    obtain ⟨l,r,eq⟩ := List.append_of_mem mem
    exact (empty l x r eq).1

/-- 有权接管任一实参时，该名字只持有物理对象或一份占位。 -/
theorem reset {x : Nat} (one : count f x = 1) (env : g.env = put f.env x none)
    (vac : g.vacant = f.vacant.erase x) : Delta f g (.free x) := by
  rcases count_one one with ⟨someSlot,absent⟩ | ⟨missing,mem⟩
  · obtain ⟨s,hit⟩ := Option.isSome_iff_exists.mp someSlot
    exact withdrawn env (vac.trans (List.erase_of_not_mem absent)) hit
  have same : g.env = f.env := by
    rw [env]; ext i
    by_cases eq : i = x <;> simp [put,eq,missing]
  exact NameBalance.vacant_free same vac (List.count_pos_iff.mp (by omega))

theorem replaced {x : Nat} (one : count f x = 1)
    (value : (∃ s, g.env = put f.env x (some s) ∧ g.vacant = f.vacant.erase x) ∨
      (g.env = put f.env x none ∧ g.vacant = x :: f.vacant.erase x)) : Steps f g [] := by
  intro i
  rw [net_nil,Int.add_zero]
  by_cases eq : i = x
  · subst i; rw [one]
    rcases value with ⟨_,env,vac⟩ | ⟨env,vac⟩ <;>
      simp [count,env,vac,mark,put,List.count_erase_self] <;>
      unfold count mark at one <;> split at one <;> omega
  rcases value with ⟨_,env,vac⟩ | ⟨env,vac⟩ <;>
    simp [count,env,vac,mark,put,eq,Ne.symm eq,List.count_erase_of_ne]

end Accord.NameBalance
