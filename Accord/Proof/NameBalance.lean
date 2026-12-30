import Accord.Proof.Replay
import Accord.Interpreter.Runtime

/-! 资源责任按名字计数。占位也算一项责任，两个共享参数按两个名字分别计数。
    只用于证明，解释器和生成代码不携带计数表。 -/
namespace Accord.NameBalance
open Run SHITalgebra Projection

def mark (env : Owner.Env) (i : Nat) : Int := if (env i).isSome then 1 else 0

def count (f : Frame) (i : Nat) : Int := mark f.env i + (f.vacant.count i : Int)

def unit (i x : Nat) : Int := if i = x then 1 else 0

def change (i : Nat) : Owner.Instr → Int
  | .create x .. => unit i x
  | .move x y => unit i y - unit i x
  | .free x => - unit i x
  | .write .. | .read .. => 0

def net (i : Nat) (xs : List Owner.Instr) : Int := (xs.map (change i)).sum

theorem net_append (i : Nat) (xs ys : List Owner.Instr) :
    net i (xs ++ ys) = net i xs + net i ys := by simp [net]

theorem net_cons (i : Nat) (op : Owner.Instr) xs :
    net i (op :: xs) = change i op + net i xs := by simp [net]

theorem net_nil (i : Nat) : net i [] = 0 := rfl

theorem net_one (i : Nat) (op : Owner.Instr) : net i [op] = change i op := by simp [net]

variable {e e' : Owner.Env} {f g : Frame} {x y s : Nat}

theorem resolved {op ops} (ok : Owner.resolve e op = some (e',ops)) (i : Nat) :
    mark e' i = mark e i + change i op := by
  cases op with
  | create x s n =>
    cases hx : e x <;> simp [Owner.resolve,hx] at ok
    obtain ⟨rfl,rfl⟩ := ok
    by_cases eq : i = x <;> simp [eq,mark,put,change,unit,hx]
  | move x y =>
    cases hx : e x <;> cases hy : e y <;> simp [Owner.resolve,hx,hy] at ok
    obtain ⟨rfl,rfl⟩ := ok
    have ne : x ≠ y := by rintro rfl; rw [hy] at hx; contradiction
    by_cases a : i = x
    · simp [mark,a,Owner.transfer,Owner.swap,hx,hy,change,unit,ne]
    by_cases b : i = y <;> simp [mark,Owner.transfer,Owner.swap,a,b,hx,hy,change,unit,Ne.symm ne]
  | free x =>
    cases hx : e x <;> simp [Owner.resolve,hx] at ok
    obtain ⟨rfl,rfl⟩ := ok
    by_cases eq : i = x <;> simp [eq,mark,put,change,unit,hx]
  | read x | write x _ =>
    cases hx : e x <;> simp [Owner.resolve,hx] at ok
    all_goals simp [← ok.1,change]

theorem lowered {xs ops} (ok : Owner.lower e xs = some (e',ops)) (i : Nat) :
    mark e' i = mark e i + net i xs := by
  induction xs generalizing e ops with
  | nil => simp [Owner.lower] at ok; simp [ok,net]
  | cons op xs ih =>
    rw [Owner.lower] at ok
    obtain ⟨⟨_,_⟩,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [ih tail,resolved one,net_cons,Int.add_assoc]

theorem erase_net (i : Nat) (xs) : net i (xs.map Projection.Replay.eraseHint) = net i xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,net_cons,net_cons,ih]; cases x <;> rfl

theorem replay {a b : Replay.Cursor} {xs ys} (ok : Replay.run a xs = some (b,ys)) (i : Nat) :
    mark b.frame.env i = mark a.frame.env i + net i xs := by
  have hit := Owner.Frame.advance_iff.mp (Replay.advance ok)
  unfold Owner.evalWith at hit
  obtain ⟨⟨_,_⟩,lo,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  rw [lowered lo,← erase_net i ys,Replay.same_ops ok,erase_net]

theorem vacant_drop {xs : List Nat} (mem : x ∈ xs) (i : Nat) :
    ((xs.erase x).count i : Int) = xs.count i - unit i x := by
  by_cases eq : i = x
  · subst i; rw [List.count_erase_self,Int.ofNat_sub (List.count_pos_iff.mpr mem)]
    simp [unit]
  · simp [List.count_erase_of_ne eq,unit,eq]

theorem vacant_add (xs : List Nat) (x i : Nat) :
    ((x :: xs).count i : Int) = xs.count i + unit i x := by
  by_cases eq : i = x <;> simp [unit,eq,Ne.symm]

theorem add_mark (empty : e x = none) (s i : Nat) :
    mark (put e x (some s)) i = mark e i + unit i x := by
  by_cases eq : i = x <;> simp [mark,put,unit,eq,empty]

theorem remove_mark (name : e x = some s) (i : Nat) :
    mark (put e x none) i = mark e i - unit i x := by
  by_cases eq : i = x <;> simp [mark,put,unit,eq,name]

def Delta (f g : Frame) (op : Owner.Instr) :=
  ∀ i, count g i = count f i + change i op

def Steps (f g : Frame) (xs : List Owner.Instr) :=
  ∀ i, count g i = count f i + net i xs

theorem Delta.single {op} (h : Delta f g op) : Steps f g [op] :=
  fun i => by rw [net_one,h]

theorem Steps.same (env : g.env = f.env) (vac : g.vacant = f.vacant) : Steps f g [] :=
  fun i => by simp [net,count,env,vac]

theorem Steps.append {m xs ys} (h : Steps f m xs) (r : Steps m g ys) :
    Steps f g (xs ++ ys) := fun i => by rw [r,h,net_append,Int.add_assoc]

theorem allocated (env : g.env = put f.env x (some s)) (v : g.vacant = f.vacant)
    (free : f.env x = none) (hint data : Nat) : Delta f g (.create x hint data) := by
  intro i
  simp only [count,env,add_mark free,v,change]
  omega

theorem withdrawn (env : g.env = put f.env x none) (v : g.vacant = f.vacant)
    (used : f.env x = some s) : Delta f g (.free x) := by
  intro i
  simp only [count,env,remove_mark used,v,change]
  omega

theorem vacant_new (env : g.env = f.env) (v : g.vacant = x :: f.vacant)
    (hint data : Nat) : Delta f g (.create x hint data) := by
  intro i
  simp only [count,env,v,vacant_add,change]
  omega

theorem vacant_free (env : g.env = f.env) (v : g.vacant = f.vacant.erase x)
    (mem : x ∈ f.vacant) : Delta f g (.free x) := by
  intro i
  simp only [count,env,v,vacant_drop mem,change]
  omega

theorem count_one {i : Nat} (one : count f i = 1) :
    ((f.env i).isSome ∧ i ∉ f.vacant) ∨ (f.env i = none ∧ f.vacant.count i = 1) := by
  cases name : f.env i <;> simp [count,mark,name] at one ⊢
  · omega
  · exact List.count_eq_zero.mp (by omega)

theorem count_zero {i : Nat} (zero : count f i = 0) :
    f.env i = none ∧ i ∉ f.vacant := by
  cases name : f.env i <;> simp [count,mark,name] at zero ⊢
  · exact List.count_eq_zero.mp zero
  · omega

end Accord.NameBalance
