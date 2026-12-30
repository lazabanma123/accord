import Accord.Optimization.C11ValueRange

/-! 每次进入严格小于的循环时都能重新获得计数器上界。
只在唯一写回位于循环尾的情况下，向纯计算块提供这个事实。 -/
namespace Accord.C11.Counter

structure Fact where
  slot : Nat
  domain : IntRange
  limit : Int

def Fact.bounds (f : Fact) : IntRange := ⟨f.domain.lo, f.limit - 1⟩

def Fact.env (f : Fact) : ValueRange.Env :=
  [(f.slot, {scalar := {ints := some f.bounds}})]

-- 条件的两侧按同一整数类型降级。动态上限只需要在比较时落在类型内，
-- 循环体中可修改它。让比较后的旧计数值一直存活到最后一条赋值。
private def condition : List Op → Option Fact
  | [.get i,.get _,.binary _ .lt r] => some ⟨i,r,r.hi⟩
  | [.get i,.push n,.binary _ .lt r] => do
    guard (r.fits n)
    return ⟨i,r,n⟩
  | _ => none

-- 值槽、资源槽分开编号。调用的更新参数与复合返回、解包、元素读取
-- 都可能绕开普通 set。即使位于分支或嵌套循环中也必须检查。
private def preserves (i : Nat) : Op → Bool
  | .set x => i != x
  | .invoke _ args _ out _ =>
    !args.contains (.update,i) && out.all (fun fs => fs.all (fun field => field.1 != i))
  | .openCell _ fs _ | .gather fs => fs.all fun field => field.1 != i
  | .elements (.get _ x _) _ | .elements (.take _ x _ _) _ => x != i
  | .elements .. | .get .. | .host .. | .acquire .. | .push .. | .binary .. | .text .. | .floating ..
  | .convert .. | .function .. | .worker .. | .launch .. | .inactive .. | .apply ..
  | .seal .. | .port .. | .pack .. | .field .. | .drop | .available | .storage ..
  | .ret | .mem .. | .vacant .. | .fresh .. | .duplicate .. => true

private def tail (f : Fact) : Code → Bool
  | .seq a (.block []) => tail f a
  | .seq a b => a.allOps (preserves f.slot) && tail f b
  | .block [.get i,.push 1,.binary _ .add r,.set j] =>
    i == f.slot && i == j && r.lo == f.domain.lo && r.hi == f.domain.hi
  | _ => false

def certify (test : List Op) (body : Code) : Option Fact := do
  let f ← condition test
  guard (f.domain.lo < f.limit && f.limit ≤ f.domain.hi && tail f body)
  return f

theorem guard_bounds {f : Fact} {x n : Int} (typed : f.domain.fits x = true)
    (lt : x < n) (le : n ≤ f.limit) : f.bounds.fits x = true := by
  unfold Fact.bounds
  simp [IntRange.fits] at *
  omega

theorem add_safe (ok : certify test body = some f) (hx : f.bounds.fits x = true) :
    f.domain.checked_add x 1 = some (x + 1) := by
  simp only [certify, Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at ok
  obtain ⟨g, _, h⟩ := ok
  split at h <;> simp at h
  subst g
  rename_i valid
  have upper := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
  unfold Fact.bounds at hx
  simp [IntRange.fits] at hx
  have := of_decide_eq_true upper
  simp [IntRange.checked_add_spec]
  omega

end Accord.C11.Counter
