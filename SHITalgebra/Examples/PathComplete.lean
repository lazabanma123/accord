import SHITalgebra.Derived.Algebra.LoopBoundary

/-! 同一段顺序代码接在选择或循环后面。区分汇合失败、真正的坏路径和多相回边。 -/
namespace SHITalgebra.E.Paths.Examples
open Owner

def pick : Code :=
  .branch (.block [.create 1 1 7]) (.block [.create 1 2 35])

def use : Code := .block [.read 1,.free 1]

def eitherSlot : Code := .seq pick use

-- 同一个名字在两支指向不同的槽。共享后段第一次读取时，两条路径都仍有所有者。
theorem later_join : Closed eitherSlot ∧ ¬ Accepted eitherSlot ∧
    Accepted (normalize eitherSlot) ∧ Same (normalize eitherSlot) eitherSlot := by
  have pass : Accepted (normalize eitherSlot) := by unfold Accepted; decide
  exact ⟨(normalize_iff.mp pass).1,by unfold Accepted; decide,pass,normalize_paths⟩

-- 只改一臂的名字。原后段就会读空，移动汇合点也不能使它安全。
def wrongName : Code :=
  .seq (.branch (.block [.create 1 1 7]) (.block [.create 2 2 35])) use

theorem bad_path : ¬ Closed wrongName ∧ ¬ Accepted (normalize wrongName) := by
  have bad : ¬ Accepted (normalize wrongName) := by unfold Accepted; decide
  exact ⟨fun h => bad ((loopFree_iff (by exact ⟨⟨trivial,trivial⟩,trivial⟩)).mpr h),bad⟩

def setup : Code := .block [.create 1 1 7,.create 2 2 35]
def exchange : Code := .block [.move 1 3,.move 2 1,.move 3 2]
def finish : Code := .block [.read 1,.free 1,.free 2]

-- 一次交换不恢复所有者，两次恢复。奇数轮和偶数轮都能安全读取和清理。
def swaps : Code := .seq setup (.seq (.loop exchange) finish)

theorem alternating : Closed swaps ∧ ¬ Accepted swaps ∧ ¬ Accepted (normalize swaps) := by
  refine ⟨two_phase ?_,?_,?_⟩ <;> unfold Accepted <;> decide

-- 循环内部分支不必在原汇合点对齐。整轮结束时，两支都恢复空表。
theorem nested : Closed (.loop eitherSlot) ∧ ¬ Accepted (.loop eitherSlot) ∧
    Accepted (normalize (.loop eitherSlot)) := by
  have pass : Accepted (normalize (.loop eitherSlot)) := by unfold Accepted; decide
  exact ⟨(normalize_iff.mp pass).1,by unfold Accepted; decide,pass⟩

-- 即使任意更换目标代码，单轮轨迹中的两次测试也锁定了要恢复的那一张表。
theorem no_exact_rewrite : ¬ ∃ q, Same q swaps ∧ Accepted q := by
  rintro ⟨q,same,ok⟩
  obtain ⟨m,init,back⟩ := single_round
    (xs := [.create 1 1 7,.create 2 2 35])
    (ys := [.move 1 3,.move 2 1,.move 3 2])
    (zs := [.read 1,.free 1,.free 2]) ok
    ((same _).mpr (.seq .block (.seq (.again .block .stop) .block)))
  have hit : (Frame.start.advance [.create 1 1 7,.create 2 2 35]).isSome = true := rfl
  have eq := Option.some.inj (init.symm.trans (Option.some_get hit).symm)
  subst m
  have wrong := congrArg (fun x => x.map fun (s : State) => s.env 1) back
  change some (some 2) = some (some 1) at wrong
  contradiction

-- 若只观察资源指令，则相同交换循环已有等价的合格写法。
theorem regrouped : ∃ q, SameOps swaps q ∧ Accepted q := by
  refine ⟨.seq setup (paired exchange finish),paired_ops.after,?_⟩
  unfold Accepted
  decide

end SHITalgebra.E.Paths.Examples
