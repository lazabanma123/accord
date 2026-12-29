import Accord.IR.Plan

/-! 在密集向量访问器的控制流上检查复合结果槽。正常返回和落到结尾都需要
恰好一次 gather。返回字段的顺序和类型仍由调用点检查。 -/
namespace Accord.C11.ResultSlot

abbrev Fields := List (Nat × Ty)

def layoutOK (fields : Fields) : Op → Bool
  | .gather actual => actual.map Prod.snd == fields.map Prod.snd
  | _ => true

def gather? : Op → Option Fields
  | .gather fields => some fields
  | _ => none

-- 限定在访问器子集，拒绝循环、调用和其他出口。ret 消费栈顶，真正跳转在 exit。
private def supported : Code → Bool
  | .block xs => xs.all fun op => match op with
    | .push .. | .get .. | .set .. | .binary .. | .floating .. | .convert ..
    | .pack .. | .field .. | .drop | .port .. | .ret | .gather ..
    | .mem (.read _) _ | .mem (.write _ _) _ | .elements (.get ..) _ | .elements (.set ..) _ => true
    | _ => false
  | .seq a b | .branch a b => supported a && supported b
  | .exit .returned => true
  | _ => false

-- 从后往前传递后续路径共同的写入次数。分支不一致时为 none，提前返回不执行后续。
private def count : Code → Option Nat → Option Nat
  | .block xs, k => k.map ((xs.filterMap gather?).length + ·)
  | .seq a b, k => count a (count b k)
  | .branch a b, k =>
    let n := count a k
    if n = count b k then n else none
  | .exit .returned, _ => some 0
  | _, _ => none

def complete (code : Code) : Bool := supported code && count code (some 0) == some 1

-- true 表示已返回，false 表示正常落到后继。
inductive Path : Code → List Op → Bool → Prop where
  | block (xs) : Path (.block xs) xs false
  | returned : Path (.exit .returned) [] true
  | stop : Path a xs true → Path (.seq a b) xs true
  | next : Path a xs false → Path b ys done → Path (.seq a b) (xs ++ ys) done
  | left : Path a xs done → Path (.branch a b) xs done
  | right : Path b xs done → Path (.branch a b) xs done

variable {code : Code} {xs : List Op} {done : Bool}

private theorem count_path (path : Path code xs done) {k : Option Nat} {n : Nat}
    (ok : count code k = some n) :
    ∃ m, (if done then some 0 else k) = some m ∧ n = (xs.filterMap gather?).length + m := by
  induction path generalizing k n with
  | block xs =>
    cases k <;> simp [count] at ok
    exact ⟨_, rfl, ok.symm⟩
  | returned => simp [count] at ok; simp [ok]
  | stop _ ih => exact ih (k := count _ k) ok
  | next _ _ ih jh =>
    obtain ⟨m, tail, first⟩ := ih (k := count _ k) ok
    obtain ⟨r, last, second⟩ := jh tail
    exact ⟨r, last, by simp [first, second, Nat.add_assoc]⟩
  | left _ ih =>
    rw [count] at ok
    split at ok <;> first | contradiction | exact ih ok
  | right _ ih =>
    rw [count] at ok
    split at ok
    · rename_i same
      exact ih (same.symm.trans ok)
    · contradiction

theorem exactly_once (ok : complete code = true) (path : Path code xs done) :
    ∃ fs, xs.filterMap gather? = [fs] := by
  have one := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨m, tail, num⟩ := count_path path one
  apply List.length_eq_one_iff.mp
  cases done <;> simp at tail <;> omega

private theorem Path.all (path : Path code xs done) (p : Op → Bool) (ok : code.allOps p) :
    xs.all p := by
  induction path <;> simp [Control.allOps] at * <;> grind

-- 在调用者给定的一个下标上观察写入。gather 之外的指令不读写结果槽。
def resultAt {α : Type} (read : Nat × Ty → α) (xs : List Op) (i : Nat) (old : α) : α :=
  (xs.filterMap gather?).foldl (fun prev fs => (fs[i]?.map read).getD prev) old

theorem output_eq {α : Type} (ok : complete code = true) (path : Path code xs done)
    {fields : Fields} (layout : code.allOps (layoutOK fields))
    (read : Nat × Ty → α) (i : Nat) (hi : i < fields.length) (scratch fresh : α) :
    resultAt read xs i scratch = resultAt read xs i fresh := by
  obtain ⟨fs, one⟩ := exactly_once ok path
  have mem : fs ∈ xs.filterMap gather? := by simp [one]
  obtain ⟨op, member, wrote⟩ := List.mem_filterMap.mp mem
  have matched := List.all_eq_true.mp (path.all _ layout) op member
  unfold gather? at wrote
  split at wrote <;> cases wrote
  have size := List.length_eq_of_beq (show (fs.map Prod.snd == fields.map Prod.snd) = true from matched)
  simp at size
  simp [resultAt, one, List.getElem?_eq_getElem (show i < fs.length by omega)]

end Accord.C11.ResultSlot
