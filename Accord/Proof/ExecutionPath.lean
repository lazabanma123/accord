import Accord.IR.Plan
import Accord.Proof.Replay

/-! 单个过程的计算指令路径与整槽投影的对应。分支和循环允许任意选择，
    调用只观察本过程的交接指令。这里不假定条件的实际取值或循环终止。 -/
namespace Accord
open SHITalgebra
open Projection

/-- 记录计算指令以及本次控制流目的地。只有正常完成才能进入顺序后段。 -/
inductive ExecutionPath : Code → List Op → Option Exit → Prop where
  | block : ExecutionPath (.block ops) ops none
  | exit : ExecutionPath (.exit d) [] (some d)
  | next : ExecutionPath a xs none → ExecutionPath b ys d → ExecutionPath (.seq a b) (xs ++ ys) d
  | skip : ExecutionPath a xs (some d) → ExecutionPath (.seq a b) xs (some d)
  | left : ExecutionPath a xs d → ExecutionPath (.branch a b) xs d
  | right : ExecutionPath b xs d → ExecutionPath (.branch a b) xs d
  | done : ExecutionPath (.loop test body) test none
  | stop : ExecutionPath body xs (some .stop) → ExecutionPath (.loop test body) (test ++ xs) none
  | ret : ExecutionPath body xs (some .returned) →
      ExecutionPath (.loop test body) (test ++ xs) (some .returned)
  | again : (d = none ∨ d = some .again) → ExecutionPath body xs d →
      ExecutionPath (.loop test body) ys out →
      ExecutionPath (.loop test body) ((test ++ xs) ++ ys) out

/-- 先展开一条路径再投影，与先投影整棵树再沿原路径选择，保持相同的效果次序和出口。 -/
theorem ExecutionPath.project {p ops d} (path : ExecutionPath p ops d) :
    Projection.Path p.project (ops.flatMap Op.effects) d := by
  induction path with
  | block => exact .block
  | exit => exact .exit
  | next _ _ l r => rw [List.flatMap_append]; exact .next l r
  | skip _ ih => exact .skip ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | done => exact .done
  | stop _ ih => rw [List.flatMap_append]; exact .stop ih
  | ret _ ih => rw [List.flatMap_append]; exact .ret ih
  | again dest _ _ first more =>
    rw [List.flatMap_append,List.flatMap_append]
    exact .again dest first more

/-- 每条返回路径给出一份可独立送入 E 的见证。回放仅可更改创建时的槽位提示。 -/
theorem ExecutionPath.safe {p : Code} {ops} (ok : p.project.check = true)
    (path : ExecutionPath p ops (some .returned)) :
    ∃ d ys, Replay.run {} (ops.flatMap Op.effects) = some (d,ys) ∧
      (E.check [] (.part (.core (.block ys)))).isSome = true ∧ Owner.ClosedRun ys ∧
      ys.map Replay.eraseHint = (ops.flatMap Op.effects).map Replay.eraseHint ∧
      ∀ zs, zs <+: ys → Owner.SafeRun zs := by
  obtain ⟨d,ys,hit,pass,closed⟩ := Replay.checked ok path.project
  exact ⟨d,ys,hit,pass,closed,Replay.same_ops hit,fun _ => Replay.prefix_safe ok path.project hit⟩

/-- 可在块内、测试内或任一轮循环体内停止观察，不要求已有返回路径。 -/
inductive ExecutionPrefix : Code → List Op → Prop where
  | block : xs <+: ops → ExecutionPrefix (.block ops) xs
  | exit : ExecutionPrefix (.exit d) []
  | first : ExecutionPrefix a xs → ExecutionPrefix (.seq a b) xs
  | next : ExecutionPath a xs none → ExecutionPrefix b ys → ExecutionPrefix (.seq a b) (xs ++ ys)
  | left : ExecutionPrefix a xs → ExecutionPrefix (.branch a b) xs
  | right : ExecutionPrefix b xs → ExecutionPrefix (.branch a b) xs
  | test : xs <+: ops → ExecutionPrefix (.loop ops b) xs
  | body : ExecutionPrefix b xs → ExecutionPrefix (.loop test b) (test ++ xs)
  | again : (d = none ∨ d = some .again) → ExecutionPath b xs d →
      ExecutionPrefix (.loop test b) ys → ExecutionPrefix (.loop test b) ((test ++ xs) ++ ys)

-- 可任意选择尚未执行的分支，并令下一次循环测试为假。这只是语法上的补全。
private theorem somePath (p : Code) : ∃ xs d, ExecutionPath p xs d := by
  induction p with
  | block => exact ⟨_,_,.block⟩
  | exit => exact ⟨_,_,.exit⟩
  | loop => exact ⟨_,_,.done⟩
  | branch _ _ a _ =>
    obtain ⟨_,_,left⟩ := a
    exact ⟨_,_,.left left⟩
  | seq _ _ a b =>
    obtain ⟨_,d,left⟩ := a
    cases d with
    | some e => exact ⟨_,_,.skip left⟩
    | none =>
      obtain ⟨_,_,right⟩ := b
      exact ⟨_,_,.next left right⟩

theorem ExecutionPrefix.extend {p ops} (pre : ExecutionPrefix p ops) :
    ∃ tail d, ExecutionPath p (ops ++ tail) d := by
  induction pre with
  | block part | test part =>
    obtain ⟨tail,rfl⟩ := part
    first | exact ⟨tail,none,.block⟩ | exact ⟨tail,none,.done⟩
  | exit => exact ⟨[],_,.exit⟩
  | @first _ _ b _ ih =>
    obtain ⟨tail,d,left⟩ := ih
    cases d with
    | some e => exact ⟨tail,_,.skip left⟩
    | none =>
      obtain ⟨ys,e,right⟩ := somePath b
      exact ⟨tail ++ ys,e,by rw [← List.append_assoc]; exact .next left right⟩
  | next left _ ih =>
    obtain ⟨tail,d,right⟩ := ih
    exact ⟨tail,d,by rw [List.append_assoc]; exact .next left right⟩
  | left _ ih =>
    obtain ⟨tail,d,h⟩ := ih
    exact ⟨tail,d,.left h⟩
  | right _ ih =>
    obtain ⟨tail,d,h⟩ := ih
    exact ⟨tail,d,.right h⟩
  | @body _ _ test _ ih =>
    obtain ⟨tail,d,h⟩ := ih
    by_cases back : d = none ∨ d = some .again
    · refine ⟨tail ++ test,none,?_⟩
      simpa only [List.append_assoc] using ExecutionPath.again (test := test) back h .done
    cases d with
    | none => exact absurd (.inl rfl) back
    | some e =>
      cases e with
      | again => exact absurd (.inr rfl) back
      | stop => exact ⟨tail,none,by rw [List.append_assoc]; exact .stop h⟩
      | returned => exact ⟨tail,some .returned,by rw [List.append_assoc]; exact .ret h⟩
  | again dest first _ ih =>
    obtain ⟨tail,d,more⟩ := ih
    exact ⟨tail,d,by rw [List.append_assoc]; exact .again dest first more⟩

/-- 即便原程序不终止，已观察到的指令仍能独立回放。前缀只要求安全，允许有活资源。 -/
theorem ExecutionPrefix.safe {p : Code} {ops} (ok : p.project.check = true)
    (pre : ExecutionPrefix p ops) :
    ∃ d ys, Replay.run {} (ops.flatMap Op.effects) = some (d,ys) ∧
      ys.map Replay.eraseHint = (ops.flatMap Op.effects).map Replay.eraseHint ∧
      Owner.SafeRun ys ∧ ∀ zs, zs <+: ys → Owner.SafeRun zs := by
  obtain ⟨tail,_,path⟩ := pre.extend
  obtain ⟨_,_,hit,pass⟩ := Replay.checked_any ok path.project
  rw [List.flatMap_append] at hit
  obtain ⟨d,ys,part,sub⟩ := Replay.run_prefix hit (List.prefix_append _ _)
  exact ⟨d,ys,part,Replay.same_ops part,E.Program.safe_prefix pass .done sub,
    fun _ before => E.Program.safe_prefix pass .done (before.trans sub)⟩

end Accord
