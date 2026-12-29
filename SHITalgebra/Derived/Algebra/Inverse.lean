import SHITalgebra.Derived.Algebra.Action

/-! 在所有者映射上给 F 补回当前槽号。反向执行只恢复名字绑定。 -/
namespace SHITalgebra.Owner.Algebra
open Observation

theorem create_converse (a b : State) (x : Name) (s : Slot) (n : Nat) :
    (denote [.create x s n]).graph a b ↔
    (denote [.free x]).graph b a ∧ b.val x = some s := by
  change Path a.val _ b.val ↔ Path b.val _ a.val ∧ _
  simp only [Path, exists_eq_right, Step]
  constructor
  · rintro ⟨vac,_,eq⟩
    rw [← eq]
    refine ⟨⟨by simp [put],?_⟩,by simp [put]⟩
    funext y
    by_cases hit : y = x <;> simp [put,hit,vac]
  · rintro ⟨⟨_,eq⟩,hit⟩
    rw [← eq]
    obtain ⟨t,ok⟩ := b.property
    refine ⟨by simp [put],?_,?_⟩
    · intro y
      by_cases h : y = x
      · simp [put,h]
      · simpa [put,h] using (show b.val y ≠ some s from fun hy => h (ok.unique hy hit))
    · funext y
      by_cases h : y = x <;> simp [put,h,hit]

theorem free_has_unique_slot (a b : State) (x : Name) (n : Nat) :
    (denote [.free x]).graph b a ↔
      ∃ s, (denote [.create x s n]).graph a b ∧
        ∀ t, (denote [.create x t n]).graph a b → t = s := by
  simp only [create_converse]
  constructor
  · intro f
    have occupied : (b.val x).isSome := by
      change Path b.val [.free x] a.val at f
      simp only [Path,exists_eq_right,Step] at f
      exact f.1
    obtain ⟨s,hit⟩ := Option.isSome_iff_exists.mp occupied
    exact ⟨s,⟨f,hit⟩,fun _ h => Option.some.inj (h.2.symm.trans hit)⟩
  · rintro ⟨_,⟨f,_⟩,_⟩
    exact f

namespace Tagged

-- 读写和初值保留在正向指令中。逆只在所有者映射上解释。
inductive Letter where
  | create (x : Name) (s : Slot) (n : Nat)
  | free (x : Name) (s : Slot)
  | move (x y : Name)
  | read (x : Name)
  | write (x : Name) (n : Nat)
  deriving DecidableEq, Repr

def erase : Letter → Instr
  | .create x s n => .create x s n
  | .free x _ => .free x
  | .move x y => .move x y
  | .read x => .read x
  | .write x n => .write x n

def tag (e : Env) : Instr → Option Letter
  | .create x s n => some (.create x s n)
  | .free x => (e x).map (.free x)
  | .move x y => some (.move x y)
  | .read x => some (.read x)
  | .write x n => some (.write x n)

-- 沿原来的名字解析路径取槽号。占用检查仍属于 evalWith。
def record (e : Env) : List Instr → Option (List Letter)
  | [] => some []
  | i :: p => do
    let (f,_) ← resolve e i
    let j ← tag e i
    return j :: (← record f p)

def Runs (a : State) : List Letter → State → Prop
  | [], b => a = b
  | j :: p, b => tag a.val (erase j) = some j ∧
      ∃ m : State, (denote [erase j]).graph a m ∧ Runs m p b

variable {a b c : State} {p q : List Letter}

private theorem next {i : Instr} (ok : (denote [i]).graph a b) :
    ∃ ops j, resolve a.val i = some (b.val,ops) ∧ tag a.val i = some j ∧ erase j = i := by
  change Path a.val [i] b.val at ok
  simp only [Path,exists_eq_right] at ok
  cases i with
  | create x s n =>
    obtain ⟨vac,_,eq⟩ := ok
    exact ⟨[.create s n],.create x s n,by simp [resolve,vac,eq],rfl,rfl⟩
  | move x y =>
    obtain ⟨live,vac,eq⟩ := ok
    obtain ⟨s,bound⟩ := Option.isSome_iff_exists.mp live
    exact ⟨[],.move x y,by simp [resolve,bound,vac,eq],rfl,rfl⟩
  | free x | read x | write x _ =>
    obtain ⟨live,eq⟩ := ok
    obtain ⟨s,bound⟩ := Option.isSome_iff_exists.mp live
    simp [resolve,tag,bound,eq,erase]

private theorem cons_graph (a b : State) (i : Instr) (xs : List Instr) :
    (denote (i :: xs)).graph a b ↔
    ∃ m : State, (denote [i]).graph a m ∧ (denote xs).graph m b := by
  rw [show i :: xs = [i] ++ xs from rfl,denote_append,graph_mul]

theorem Runs.erase_record (h : Runs a p b) :
    (denote (p.map erase)).graph a b ∧ record a.val (p.map erase) = some p := by
  induction p generalizing a with
  | nil =>
    change a = b at h
    exact ⟨by rw [List.map_nil,denote_nil]; exact h,rfl⟩
  | cons j p ih =>
    obtain ⟨hit,m,first,rest⟩ := h
    obtain ⟨ops,_,step,_⟩ := next first
    obtain ⟨path,marked⟩ := ih rest
    exact ⟨(cons_graph ..).mpr ⟨m,first,path⟩, by simp [record,step,hit,marked]⟩

-- 每条成功路径唯一确定标注。单有 record 成功不能证明资源合法。
theorem lift_iff (xs : List Instr) :
    (denote xs).graph a b ↔ ∃ p, p.map erase = xs ∧ Runs a p b := by
  constructor
  · induction xs generalizing a with
    | nil =>
      rw [denote_nil]
      exact fun h => ⟨[],rfl,h⟩
    | cons i xs ih =>
      intro h
      obtain ⟨m,first,last⟩ := (cons_graph ..).mp h
      obtain ⟨_,j,_,hit,eq⟩ := next first
      obtain ⟨tail,orig,path⟩ := ih last
      exact ⟨j :: tail,by simp [eq,orig],by rw [eq]; exact hit,m,by rw [eq]; exact first,path⟩
  · rintro ⟨p,rfl,path⟩
    exact path.erase_record.1

theorem Runs.unique (h : Runs a p b) (k : Runs a q c) (same : p.map erase = q.map erase) :
    p = q ∧ b = c := by
  obtain ⟨left,l⟩ := h.erase_record
  obtain ⟨right,r⟩ := k.erase_record
  rw [same] at left l
  exact ⟨Option.some.inj (l.symm.trans r),Action.deterministic left right⟩

-- 0 仅作初值占位。写退化为同名读，仅检验绑定，不能逆推出覆盖前的值。
def back : Letter → Letter
  | .create x s _ => .free x s
  | .free x s => .create x s 0
  | .move x y => .move y x
  | .read x => .read x
  | .write x _ => .read x

def reverse (xs : List Letter) := xs.reverse.map back

theorem append (a b : State) (p q : List Letter) :
    Runs a (p ++ q) b ↔ ∃ m, Runs a p m ∧ Runs m q b := by
  induction p generalizing a with
  | nil => simp [Runs]
  | cons j p ih =>
    simp only [List.cons_append,Runs,ih]
    grind

private theorem singleton_iff (a b : State) (j : Letter) :
    Runs a [j] b ↔ tag a.val (erase j) = some j ∧ (denote [erase j]).graph a b := by
  simp [Runs]

theorem back_iff (a b : State) (j : Letter) : Runs a [j] b ↔ Runs b [back j] a := by
  rw [singleton_iff,singleton_iff]
  cases j with
  | create x s n =>
    simp only [erase,tag,back,create_converse]
    cases b.val x <;> simp [and_comm]
  | free x s =>
    simp only [erase,tag,back,create_converse]
    cases a.val x <;> simp [and_comm]
  | move x y => simp [erase,tag,back,move_converse a b x y]
  | read x | write x _ =>
    simp only [back,erase,tag,denote,Path,Step,exists_eq_right]
    grind

theorem reverse_iff (a b : State) (p : List Letter) :
    Runs a p b ↔ Runs b (reverse p) a := by
  induction p generalizing a with
  | nil => exact eq_comm (a := a) (b := b)
  | cons j p ih =>
    rw [show j :: p = [j] ++ p from rfl,append,
      show reverse ([j] ++ p) = reverse p ++ [back j] by simp [reverse],append]
    exact exists_congr fun m => by rw [back_iff a m j,ih m,and_comm]

theorem Runs.deterministic (h : Runs a p b) (k : Runs a p c) : b = c :=
  Action.deterministic h.erase_record.1 k.erase_record.1

theorem Runs.injective (h : Runs a p c) (k : Runs b p c) : a = b :=
  Runs.deterministic ((reverse_iff ..).mp h) ((reverse_iff ..).mp k)

-- 相等只比较成功的入口与出口。每个元素都必须由有限的带槽指令实现。
structure Transform where
  graph : State → State → Prop
  realized : ∃ p, ∀ a b, graph a b ↔ Runs a p b

def transform (p : List Letter) : Transform :=
  ⟨fun a b => Runs a p b,p,fun _ _ => Iff.rfl⟩

namespace Transform
variable {f g : Transform}

theorem ext (h : ∀ a b, f.graph a b ↔ g.graph a b) : f = g := by
  have eq := funext fun a => funext fun b => propext (h a b)
  cases f
  cases g
  congr

theorem deterministic (h : f.graph a b) (k : f.graph a c) : b = c := by
  obtain ⟨p,spec⟩ := f.realized
  exact Runs.deterministic ((spec ..).mp h) ((spec ..).mp k)

theorem injective (h : f.graph a c) (k : f.graph b c) : a = b := by
  obtain ⟨p,spec⟩ := f.realized
  exact Runs.injective ((spec ..).mp h) ((spec ..).mp k)

instance : MonoidWithZero Transform where
  one := ⟨Eq,[],fun _ _ => Iff.rfl⟩
  zero := ⟨fun _ _ => False,[.move 0 0],by
    intro a b
    rw [singleton_iff]
    simp [erase,impossible]
    exact fun _ h => h⟩
  mul f g := ⟨fun a b => ∃ m, f.graph a m ∧ g.graph m b, by
    obtain ⟨p,l⟩ := f.realized
    obtain ⟨q,r⟩ := g.realized
    exact ⟨p ++ q,fun a b => by simp only [append,l,r]⟩⟩
  mul_assoc _ _ _ := ext fun _ _ => by
    constructor
    · rintro ⟨b,⟨a,h,k⟩,l⟩
      exact ⟨a,h,b,k,l⟩
    · rintro ⟨a,h,b,k,l⟩
      exact ⟨b,⟨a,h,k⟩,l⟩
  one_mul f := ext fun a b => by
    change (∃ c, a = c ∧ f.graph c b) ↔ f.graph a b
    simp
  mul_one _ := ext fun _ _ => exists_eq_right
  zero_mul _ := ext fun _ _ => ⟨fun ⟨_,h,_⟩ => h,False.elim⟩
  mul_zero _ := ext fun _ _ => ⟨fun ⟨_,_,h⟩ => h,False.elim⟩

instance : Inv Transform where
  inv f := ⟨fun a b => f.graph b a, by
    obtain ⟨p,spec⟩ := f.realized
    exact ⟨reverse p,fun a b => (spec b a).trans (reverse_iff b a p)⟩⟩

theorem graph_mul : (f * g).graph a b ↔ ∃ c, f.graph a c ∧ g.graph c b := Iff.rfl

theorem reverse_transform (p : List Letter) : transform (reverse p) = (transform p)⁻¹ :=
  ext fun a b => (reverse_iff b a p).symm

theorem inv_inv (f : Transform) : (f⁻¹)⁻¹ = f := rfl

theorem inv_mul (f g : Transform) : (f * g)⁻¹ = g⁻¹ * f⁻¹ :=
  ext fun _ _ => exists_congr fun _ => and_comm

theorem regular (f : Transform) : f * f⁻¹ * f = f := by
  apply ext
  intro a b
  rw [graph_mul]
  constructor
  · rintro ⟨m,⟨n,first,backward⟩,last⟩
    have eq := f.injective first (show f.graph m n from backward)
    exact eq.symm ▸ last
  · exact fun h => ⟨a,⟨b,h,h⟩,h⟩

private theorem contains_inverse (eq : f * g * f = f) (h : f.graph a b) : g.graph b a := by
  have full : (f * g * f).graph a b := by rw [eq]; exact h
  obtain ⟨c,⟨d,first,middle⟩,last⟩ := graph_mul.mp full
  have db := f.deterministic first h
  have ca := f.injective last h
  exact db ▸ ca ▸ middle

-- 逆幺半群的唯一逆条件。并不要求 f 在全部入口上有定义。
theorem inverse_iff : f * g * f = f ∧ g * f * g = g ↔ g = f⁻¹ := by
  constructor
  · rintro ⟨left,right⟩
    exact ext fun _ _ => ⟨contains_inverse right,contains_inverse left⟩
  · rintro rfl
    exact ⟨regular f,regular (f⁻¹)⟩

theorem idempotent_iff : f * f = f ↔ ∀ a b, f.graph a b → a = b := by
  constructor
  · intro eq a b h
    have full : (f * f).graph a b := by rw [eq]; exact h
    obtain ⟨m,l,r⟩ := graph_mul.mp full
    exact (f.injective h r).trans (f.deterministic l h)
  · intro fixed
    apply ext
    intro a b
    rw [graph_mul]
    constructor
    · rintro ⟨m,l,r⟩
      exact (fixed m b r) ▸ l
    · intro h
      obtain rfl := fixed a b h
      exact ⟨a,h,h⟩

theorem idempotents_commute (hf : f * f = f) (hg : g * g = g) : f * g = g * f := by
  have flip {u v : Transform} (hu : u * u = u) (hv : v * v = v) (a b : State)
      (h : (u * v).graph a b) : (v * u).graph a b := by
    obtain ⟨m,l,r⟩ := graph_mul.mp h
    obtain rfl := idempotent_iff.mp hu a m l
    obtain rfl := idempotent_iff.mp hv a b r
    exact ⟨a,r,l⟩
  exact ext fun a b => ⟨flip hf hg a b,flip hg hf a b⟩
end Transform

-- 成功入口动态选定一条带槽路径。原程序的全部出口关系由这些路径的并集给出。
theorem record_iff (xs : List Instr) :
    (denote xs).graph a b ↔
      ∃ p, record a.val xs = some p ∧ p.map erase = xs ∧ Runs b (reverse p) a := by
  rw [lift_iff]
  constructor
  · rintro ⟨p,rfl,h⟩
    exact ⟨p,h.erase_record.2,rfl,(reverse_iff ..).mp h⟩
  · rintro ⟨p,_,same,h⟩
    exact ⟨p,same,(reverse_iff ..).mpr h⟩

-- 同一份固定标注不可能覆盖 F x 的所有成功入口，否则反向擦除后就能恢复旧槽。
theorem no_fixed_free (x : Name) :
    ¬ ∃ f : Transform, ∀ a b, (denote [.free x]).graph a b → f.graph a b := by
  rintro ⟨f,all⟩
  obtain ⟨p,spec⟩ := f.realized
  apply free_no_reverse x
  refine ⟨denote ((reverse p).map erase),fun a b h => ?_⟩
  exact ((reverse_iff ..).mp ((spec a b).mp (all a b h))).erase_record.1

-- 原来的幂等 reset 不交换。补入槽号后每个幂等作用只能是部分恒等。
theorem plain_counterexample (x : Name) :
    let f := reset x 8
    let g := reset x 9
    f * f = f ∧ g * g = g ∧ f * g ≠ g * f :=
  ⟨reset_idem x 8,reset_idem x 9,mt (reset_commute_iff x 8 9).mp (by decide)⟩

-- 核对指定标注，同时沿用原检查器。不能仅凭擦除后的程序通过就接受这条路径。
def check (e : Env) (t : Table) (p : List Letter) : Option (Env × Table) :=
  if record e (p.map erase) = some p then evalWith Table.step e t (p.map erase) else none

theorem check_iff {t : Table} (ok : OwnOK a.val t) :
    Runs a p b ↔ ∃ u, check a.val t p = some (b.val,u) := by
  constructor
  · intro h
    obtain ⟨path,marked⟩ := h.erase_record
    simp only [check,marked,ite_true]
    exact (path_iff ok _).mp path
  · rintro ⟨u,pass⟩
    unfold check at pass
    split at pass
    · rename_i marked
      have path : (denote (p.map erase)).graph a b := (path_iff ok _).mpr ⟨u,pass⟩
      obtain ⟨q,same,h⟩ := (lift_iff _).mp path
      have agree := h.erase_record.2
      rw [same,marked] at agree
      exact (Option.some.inj agree).symm ▸ h
    · contradiction

end Tagged
end SHITalgebra.Owner.Algebra
