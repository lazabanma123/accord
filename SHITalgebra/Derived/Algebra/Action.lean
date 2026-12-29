import SHITalgebra.Derived.Owner.Observation
import SHITalgebra.Derived.Algebra.Identities

/-! 整槽指令对合法所有者映射的作用。乘积按源码顺序执行，失败没有出口。 -/
namespace SHITalgebra.Owner.Algebra
open Observation

abbrev State := { e : Env // ∃ t, OwnOK e t }

-- 外延相等只比较合法入口和出口。每个元素都必须能由有限指令实现。
structure Action where
  graph : State → State → Prop
  realized : ∃ p : List Instr, ∀ a b : State, graph a b ↔ Path a.val p b.val

def denote (p : List Instr) : Action :=
  ⟨fun a b => Path a.val p b.val, p, fun _ _ => Iff.rfl⟩

theorem Action.ext {f g : Action} (h : ∀ a b, f.graph a b ↔ g.graph a b) : f = g := by
  have eq := funext fun a => funext fun b => propext (h a b)
  cases f
  cases g
  congr

theorem Action.deterministic {f : Action} {a b c : State}
    (ab : f.graph a b) (ac : f.graph a c) : b = c := by
  obtain ⟨p, rep⟩ := f.realized
  obtain ⟨t, ok⟩ := a.property
  obtain ⟨_, run⟩ := (path_iff ok p).mp ((rep a b).mp ab)
  obtain ⟨_, also⟩ := (path_iff ok p).mp ((rep a c).mp ac)
  exact Subtype.ext (Prod.mk.inj (Option.some.inj (run.symm.trans also))).1

private theorem split_path (p q : List Instr) (a c : State) :
    Path a.val (p ++ q) c.val ↔ ∃ b : State, Path a.val p b.val ∧ Path b.val q c.val := by
  obtain ⟨t, ok⟩ := a.property
  rw [path_iff ok]
  simp only [eval_append, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨u, ⟨e, v⟩, first, last⟩
    have mid := ok.after_eval first
    exact ⟨⟨e, v, mid⟩, (path_iff ok p).mpr ⟨_, first⟩, (path_iff mid q).mpr ⟨_, last⟩⟩
  · rintro ⟨b, left, right⟩
    obtain ⟨v, first⟩ := (path_iff ok p).mp left
    obtain ⟨u, last⟩ := (path_iff (ok.after_eval first) q).mp right
    exact ⟨u, (b.val, v), first, last⟩

instance : MonoidWithZero Action where
  one := ⟨Eq, [], fun _ _ => Subtype.ext_iff⟩
  zero := ⟨fun _ _ => False, [.move 0 0], by
    intro a b
    simp [Path, Step]
    grind⟩
  mul f g := ⟨fun a c => ∃ b, f.graph a b ∧ g.graph b c, by
    obtain ⟨p, hp⟩ := f.realized
    obtain ⟨q, hq⟩ := g.realized
    exact ⟨p ++ q, fun a c => by simp only [split_path, hp, hq]⟩⟩
  mul_assoc _ _ _ := Action.ext fun _ _ => by
    constructor
    · rintro ⟨b, ⟨a, h, k⟩, l⟩
      exact ⟨a, h, b, k, l⟩
    · rintro ⟨a, h, b, k, l⟩
      exact ⟨b, ⟨a, h, k⟩, l⟩
  one_mul f := Action.ext fun a b => by
    change (∃ c, a = c ∧ f.graph c b) ↔ f.graph a b
    simp
  mul_one _ := Action.ext fun _ _ => by exact exists_eq_right
  zero_mul _ := Action.ext fun _ _ => ⟨fun ⟨_, h, _⟩ => h, False.elim⟩
  mul_zero _ := Action.ext fun _ _ => ⟨fun ⟨_, _, h⟩ => h, False.elim⟩

theorem denote_nil : denote [] = 1 :=
  Action.ext fun _ _ => Subtype.ext_iff.symm

theorem denote_append (p q : List Instr) : denote (p ++ q) = denote p * denote q :=
  Action.ext (split_path p q)

theorem impossible (x : Name) : denote [.move x x] = 0 := by
  apply Action.ext
  intro a b
  change Path a.val _ b.val ↔ False
  simp [Path, Step]
  grind

-- 用现有检查器观察一段程序，追加的探针最多只需要两条指令。
def Agrees (p q : List Instr) : Prop :=
  ∀ (e : Env) (t : Table), OwnOK e t → ∀ r : List Instr, r.length ≤ 2 →
    (evalWith Table.step e t (p ++ r)).isSome = (evalWith Table.step e t (q ++ r)).isSome

private theorem recover {p q : List Instr} (agree : Agrees p q)
    {a b : State} (h : (denote p).graph a b) : (denote q).graph a b := by
  obtain ⟨t, ok⟩ := a.property
  obtain ⟨v, run⟩ := (path_iff ok p).mp h
  have accepted := agree a.val t ok [] (by simp)
  simp only [List.append_nil, run, Option.isSome_some] at accepted
  obtain ⟨⟨next, u⟩, ran⟩ := Option.isSome_iff_exists.mp accepted.symm
  have same : b.val = next := by
    apply env_eq (ok.after_eval run) (ok.after_eval ran)
    intro r short
    simpa only [eval_append, run, ran, Option.bind_some] using agree a.val t ok r short
  apply (path_iff ok q).mpr
  exact ⟨u, same.symm ▸ ran⟩

private theorem accepts {e : Env} {t : Table} (ok : OwnOK e t) (p : List Instr) :
    (evalWith Table.step e t p).isSome = true ↔
      ∃ b : State, (denote p).graph ⟨e, t, ok⟩ b := by
  constructor
  · intro h
    obtain ⟨⟨out, u⟩, ran⟩ := Option.isSome_iff_exists.mp h
    exact ⟨⟨out, u, ok.after_eval ran⟩, (path_iff ok p).mpr ⟨u, ran⟩⟩
  · rintro ⟨b, h⟩
    obtain ⟨u, ran⟩ := (path_iff ok p).mp h
    exact Option.isSome_iff_exists.mpr ⟨_, ran⟩

theorem denote_eq_iff (p q : List Instr) : denote p = denote q ↔ Agrees p q := by
  constructor
  · intro eq e t ok r _
    apply Bool.eq_iff_iff.mpr
    rw [accepts ok, accepts ok, denote_append, denote_append, eq]
  · intro h
    exact Action.ext fun _ _ => ⟨recover h, recover (fun e t ok r l => (h e t ok r l).symm)⟩

theorem graph_mul (f g : Action) (a c : State) :
    (f * g).graph a c ↔ ∃ b, f.graph a b ∧ g.graph b c := Iff.rfl

private theorem single (i : Instr) (a b : State) :
    (denote [i]).graph a b ↔ Step a.val i b.val := by simp [denote, Path]

-- 读写只检查有无绑定。此等式不涉及堆内数据。
theorem write_eq_read (x : Name) (n : Nat) :
    denote [.write x n] = denote [.read x] := by
  apply Action.ext
  simp only [single, Step, implies_true]

theorem move_converse (a b : State) (x y : Name) :
    (denote [.move x y]).graph a b ↔ (denote [.move y x]).graph b a := by
  have rev (p q : State) (i j : Name) (h : Step p.val (.move i j) q.val) :
      Step q.val (.move j i) p.val := by
    obtain ⟨t, ok⟩ := p.property
    obtain ⟨src, tmp, eq⟩ := h
    obtain ⟨s, hit⟩ := Option.isSome_iff_exists.mp src
    obtain ⟨_, _, vac, own, _⟩ := move_spec ok hit tmp
    rw [Step, ← eq, transfer_back, own, vac]
    simp
  rw [single, single]
  exact ⟨rev a b x y, rev b a y x⟩

-- 归还与取走恰好互逆，但二者复合仍需源名有绑定且临时名为空。
theorem move_roundtrip (a d : State) (x y : Name) :
    (denote [.move x y] * denote [.move y x]).graph a d ↔
      (a.val x).isSome ∧ a.val y = none ∧ a = d := by
  rw [graph_mul]
  constructor
  · rintro ⟨b, ab, bd⟩
    have eq := Action.deterministic ((move_converse a b x y).mp ab) bd
    obtain ⟨src, tmp, _⟩ := (single _ _ _).mp ab
    exact ⟨src, tmp, eq⟩
  · rintro ⟨src, tmp, rfl⟩
    obtain ⟨t, ok⟩ := a.property
    let b : State := ⟨transfer a.val x y, t, ok.transfer x y⟩
    have ab : (denote [.move x y]).graph a b := (single _ _ _).mpr ⟨src, tmp, rfl⟩
    exact ⟨b, ab, (move_converse a b x y).mp ab⟩

theorem move_restore (x y : Name) :
    denote [.move x y] * denote [.move y x] * denote [.move x y] =
      denote [.move x y] := by
  apply Action.ext
  intro a b
  rw [graph_mul]
  constructor
  · rintro ⟨c, ac, cb⟩
    obtain ⟨_, _, rfl⟩ := (move_roundtrip a c x y).mp ac
    exact cb
  · intro ab
    exact ⟨a, ⟨b, ab, (move_converse a b x y).mp ab⟩, ab⟩

theorem move_test_idem (x y : Name) :
    let test := denote [.move x y] * denote [.move y x]
    test * test = test :=
  (idem_pair (move_restore x y)).1

-- 中间可以插入任意已实现的整槽程序。出口反向移交等价于从终点正向移交。
theorem move_body_iff (a d : State) (x y : Name) (body : Action) :
    (denote [.move x y] * body * denote [.move y x]).graph a d ↔
      ∃ b c, (denote [.move x y]).graph a b ∧ body.graph b c ∧
        (denote [.move x y]).graph d c := by
  simp only [graph_mul]
  constructor
  · rintro ⟨c, ⟨b, ab, bc⟩, cd⟩
    exact ⟨b, c, ab, bc, (move_converse d c x y).mpr cd⟩
  · rintro ⟨b, c, ab, bc, dc⟩
    exact ⟨c, ⟨b, ab, bc⟩, (move_converse d c x y).mp dc⟩

theorem create_free (a b : State) (x : Name) (s : Slot) (n : Nat) :
    (denote [.create x s n] * denote [.free x]).graph a b ↔
      a.val x = none ∧ (∀ y, a.val y ≠ some s) ∧ a = b := by
  rw [← denote_append]
  change Path a.val [.create x s n, .free x] b.val ↔ _
  have restore (vac : a.val x = none) : put (put a.val x (some s)) x none = a.val := by
    funext y
    by_cases eq : y = x <;> simp [put, eq, vac]
  simp only [Path, Step, exists_eq_right]
  constructor
  · rintro ⟨mid, ⟨vac, fresh, rfl⟩, _, out⟩
    exact ⟨vac, fresh, Subtype.ext ((restore vac).symm.trans out)⟩
  · rintro ⟨vac, fresh, rfl⟩
    exact ⟨_, ⟨vac, fresh, rfl⟩, by simp [put], restore vac⟩

theorem create_free_create (x : Name) (s : Slot) (n : Nat) :
    denote [.create x s n] * denote [.free x] * denote [.create x s n] =
      denote [.create x s n] := by
  apply Action.ext
  intro a b
  rw [graph_mul]
  simp only [create_free, single, Step]
  constructor
  · rintro ⟨_, ⟨_, _, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨a, ⟨h.1, h.2.1, rfl⟩, h⟩

-- 反过来先释放再指定槽创建，会忘记原来的槽。重复这种操作是幂等的。
def reset (x : Name) (s : Slot) : Action := denote [.free x] * denote [.create x s 0]

theorem reset_idem (x : Name) (s : Slot) : reset x s * reset x s = reset x s :=
  (idem_pair (create_free_create x s 0)).2

private def blank : State := ⟨empty, {}, empty_ok⟩

private def singleton (x : Name) (s : Slot) : State :=
  ⟨put empty x (some s), _, empty_ok.after_eval
    (code := [.create x s 0]) (u := {live := put (fun _ => false) s true}) (by rfl)⟩

private theorem slot_eq {x : Name} {s t : Slot} (eq : singleton x s = singleton x t) : s = t := by
  simpa [singleton, put] using congrArg (fun a : State => a.val x) eq

private theorem erase (x : Name) (s : Slot) :
    (denote [.free x]).graph (singleton x s) blank := by
  rw [single, Step]
  refine ⟨by simp [singleton, put], ?_⟩
  funext y
  by_cases eq : y = x <;> simp [singleton, blank, empty, put, eq]

-- 即使只看成功路径，也没有一段确定性程序能从出口还原所有入口。
theorem free_no_reverse (x : Name) :
    ¬ ∃ g : Action, ∀ a b, (denote [.free x]).graph a b → g.graph b a := by
  rintro ⟨g, rev⟩
  have eq := Action.deterministic (rev _ _ (erase x 8)) (rev _ _ (erase x 9))
  exact absurd (slot_eq eq) (by decide)

private theorem reset_singleton (x : Name) (s t : Slot) :
    (reset x s).graph (singleton x t) (singleton x s) :=
  ⟨blank, erase x t, (single _ _ _).mpr ⟨rfl, by simp [blank, empty], rfl⟩⟩

-- 对同一名字先后指定两个槽。只要槽不同，颠倒顺序就会改变某个合法出口。
theorem reset_commute_iff (x : Name) (s t : Slot) :
    reset x s * reset x t = reset x t * reset x s ↔ s = t := by
  refine ⟨fun eq => ?_, by rintro rfl; rfl⟩
  have left : (reset x s * reset x t).graph (singleton x s) (singleton x t) :=
    ⟨_, reset_singleton x s s, reset_singleton x t s⟩
  have right : (reset x t * reset x s).graph (singleton x s) (singleton x s) :=
    ⟨_, reset_singleton x t s, reset_singleton x s t⟩
  rw [eq] at left
  exact slot_eq (Action.deterministic right left)

end SHITalgebra.Owner.Algebra
