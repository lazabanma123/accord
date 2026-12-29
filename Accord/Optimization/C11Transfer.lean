import Accord.IR.Plan
import Std.Data.HashSet.Lemmas

/-! 在 C11 紧凑帧上消去同槽自赋和返回时的临时引用。资源端口继续使用原计划。 -/
namespace Accord.C11.Transfer

-- 与 store 和 ac_done 一致。参数可能写回调用者，纯数值槽无需引用管理。
def localValue (p : Procedure) (x : Nat) : Bool :=
  p.arity < x && !p.numbers.ids.contains x

private def put {α : Type} (slots : Nat → α) (id : Nat) (value : α) :=
  fun x => if x = id then value else slots x

def selfStore (p : Procedure) (x : Nat) : List Op → Bool
  | .set y :: _ => x == y && localValue p x
  | _ => false

-- 模拟快照入栈、写回并弹出，值可以是记录、数组或闭包。
theorem selfStore_eq (p : Procedure) (x y : Nat) (tail : List Op)
    (ok : selfStore p x (.set y :: tail)) {α : Type} (slots : Nat → α) (stack : List α) :
    (put slots y (slots x), stack) = (slots, stack) ∧
    ([Op.get x, .set y] ++ tail).flatMap Op.effects = tail.flatMap Op.effects := by
  simp [selfStore] at ok
  rw [← ok.1]
  have same : put slots x (slots x) = slots := by
    funext i
    by_cases h : i = x <;> simp [put, h]
  simp [same, Op.effects]

-- port 只存在于资源投影中，C 发射器仍会访问它。不能跨过调用、释放、写回或另一条控制边。
def exits : Code → Bool
  | .exit .returned => true
  | .seq (.block ops) (.exit .returned) => ops.all (· matches .port _)
  | _ => false

theorem exits_ports (ops : List Op) (h : exits (.seq (.block ops) (.exit .returned))) :
    ∃ events, ops = events.map Op.port ∧ ops.flatMap Op.effects = events := by
  simp only [exits] at h
  induction ops with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons op ops ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨events, a, b⟩ := ih h.2
    have port := h.1
    split at port
    · rename_i ev
      exact ⟨ev :: events, by simp [a], by simp [Op.effects, b]⟩
    · contradiction

def finalFields : List Op → Bool
  | [.push 0, .ret] => true
  | _ => false

abbrev Field := Nat × Ty

structure Write where
  field : Field
  take : Bool

-- 由物理槽号反向标记最后一次读取。仍按原顺序写结果，较早的重复项必须复制。
def schedule (own : Nat → Bool) (fields : List Field) : Std.HashSet Nat × List Write :=
  fields.foldr (fun f (seen, writes) =>
    let take := !f.2.resource && own f.1 && !seen.contains f.1
    (seen.insert f.1, ⟨f, take⟩ :: writes)) (∅, [])

-- 用于对接发射器。不会漏写或重排字段，直接取值的一定是受管的普通局部槽。
theorem schedule_safe (p : Procedure) (fs : List Field) :
    let writes := (schedule (localValue p) fs).2
    writes.map Write.field = fs ∧
      ∀ w ∈ writes, w.take → w.field.2.resource = false ∧ p.arity < w.field.1 ∧
        p.numbers.ids.contains w.field.1 = false := by
  induction fs with
  | nil => simp [schedule]
  | cons f fs ih =>
    obtain ⟨order, safe⟩ := ih
    let plan := schedule (localValue p) fs
    let head : Write := ⟨f, !f.2.resource && localValue p f.1 && !plan.1.contains f.1⟩
    refine ⟨congrArg (List.cons f) order, ?_⟩
    intro w mem take
    change w ∈ head :: plan.2 at mem
    rcases List.mem_cons.mp mem with rfl | later
    · simp [head, localValue] at take
      simpa [head] using take.1
    · exact safe w later take

private theorem seen_iff (own : Nat → Bool) (fields : List Field) (x : Nat) :
    (schedule own fields).1.contains x = true ↔ ∃ f ∈ fields, f.1 = x := by
  induction fields with
  | nil => simp [schedule]
  | cons f fs ih =>
    change ((schedule own fs).1.insert f.1).contains x = true ↔ _
    rw [Std.HashSet.contains_insert, Bool.or_eq_true, ih]
    simp

private def readField {α : Type} (cells slots : Nat → α) (f : Field) : α :=
  if f.2.resource then cells f.1 else slots f.1

-- 独立的 r/v 两组槽。返回后，统一出口对每个受管局部值执行 drop。
private def finish {α : Type} (own : Nat → Bool) (zero : α) (slots : Nat → α) :=
  fun x => if own x then zero else slots x

private def run {α : Type} (own : Nat → Bool) (zero : α) (cells slots : Nat → α) :
    List Write → List α × (Nat → α)
  | [] => ([], finish own zero slots)
  | w :: ws =>
    let next := if w.take then put slots w.field.1 zero else slots
    let tail := run own zero cells next ws
    (readField cells slots w.field :: tail.1, tail.2)

-- 包括重复字段、参数、同号的资源槽，以及不同局部槽持有同一记录的情况。
theorem schedule_eq {α : Type} (own : Nat → Bool) (zero : α)
    (cells slots : Nat → α) (fields : List Field) :
    run own zero cells slots (schedule own fields).2 =
      (fields.map (readField cells slots), finish own zero slots) := by
  induction fields generalizing slots with
  | nil => rfl
  | cons f fs ih =>
    change run own zero cells slots (⟨f, !f.2.resource && own f.1 &&
      !(schedule own fs).1.contains f.1⟩ :: (schedule own fs).2) = _
    rw [run, ih, List.map_cons]
    split
    · rename_i take
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at take
      have same : fs.map (readField cells (put slots f.1 zero)) =
          fs.map (readField cells slots) := by
        apply List.map_congr_left
        intro g mem
        have ne : g.1 ≠ f.1 := fun eq => take.2 ((seen_iff ..).2 ⟨g, mem, eq⟩)
        simp [readField, put, ne]
      have done : finish own zero (put slots f.1 zero) = finish own zero slots := by
        funext x
        by_cases h : x = f.1
        · simp [finish, h, take.1.2]
        · simp [finish, put, h]
      rw [same, done]
    · rfl

-- 单独跟踪任意一个 v 槽对引用计数的贡献。取走原值后 ac_done 只丢弃零值。
-- 一个记录由多个槽共同持有时，把各槽的净变化相加即可。
private def reads (x : Nat) (f : Field) : Bool := f.1 == x && !f.2.resource

private def delta (x : Nat) (due : Bool) : List Write → Int
  | [] => if due then -1 else 0
  | w :: ws =>
    if reads x w.field then
      if w.take then delta x false ws else 1 + delta x due ws
    else delta x due ws

private theorem untouched (x : Nat) (own : Nat → Bool) (fs : List Field)
    (absent : (schedule own fs).1.contains x ≠ true) (due : Bool) :
    delta x due (schedule own fs).2 = (if due then -1 else 0) ∧ fs.countP (reads x) = 0 := by
  induction fs with
  | nil => simp [schedule, delta]
  | cons f fs ih =>
    have ne : f.1 ≠ x := fun h => absent ((seen_iff ..).2 ⟨f, by simp, h⟩)
    have no : (schedule own fs).1.contains x ≠ true := by
      simp only [ne_eq, seen_iff] at absent ⊢
      exact fun ⟨g,mem,eq⟩ => absent ⟨g, List.mem_cons_of_mem _ mem, eq⟩
    have skip : reads x f = false := by simp [reads, ne]
    change delta x due (⟨f,_⟩ :: (schedule own fs).2) = _ ∧ _
    simp [delta, skip, (ih no).1, (ih no).2]

-- 原路径每次读都加一，受管槽退出时减一。新路径对每个槽的净变化相同。
theorem delta_eq (x : Nat) (own : Nat → Bool) (fs : List Field) :
    delta x (own x) (schedule own fs).2 =
      (fs.countP (reads x) : Int) - (if own x then 1 else 0) := by
  induction fs with
  | nil => cases own x <;> rfl
  | cons f fs ih =>
    change delta x _ (⟨f, !f.2.resource && own f.1 &&
      !(schedule own fs).1.contains f.1⟩ :: (schedule own fs).2) = _
    rw [delta, List.countP_cons]
    by_cases used : reads x f
    · simp only [used, ite_true]
      split
      · rename_i take
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at take
        have eq : f.1 = x := by
          simp [reads] at used
          exact used.1
        subst x
        obtain ⟨d,c⟩ := untouched _ _ _ take.2 false
        simp [d,c,take.1.2]
      · rw [ih]
        omega
    · simp [used, ih]

end Accord.C11.Transfer
