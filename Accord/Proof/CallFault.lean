import Accord.Proof.ReturnProgress
import Accord.Proof.MainExit

/-! 对真实中断逐层追踪直接调用。失败可能来自深度预算、子过程或写回。
    这里保留子帧的证明，不靠错误文本猜测出错层级。 -/
namespace Accord.Run.Entry
open Acceptance

variable {code : CheckedProcedures} {n d : Nat} {f s : Frame} {err : String}
    {p : Procedure} {pre : List Op}

/-- 每个直接调用都必须给出具体的中断阶段。非直接调用暂时保留原始步骤。 -/
def Cause (code : CheckedProcedures) (n d : Nat) (childFault : ChildProof)
    (f : Frame) (err : String) : Op → Prop
  | op@(.invoke t args target fields _) =>
    (128 ≤ d ∧ err = t.error "LIMIT: 调用过深") ∨
    (d < 128 ∧ ∃ q caller child,
      let start := stamp child s!"Call {q.name}"
      code.items.find? (·.name == t.text) = some q ∧
      enter f args (Cross q args fields) = .ok (caller,child) ∧
      Routed code.items d f op q start (back q caller args target fields) ∧
      Access.Verified code n (d+1) q start ∧ Access.During code n (d+1) q start f args ∧
      ((executeCode code.items (d+1) q.code start = .error err ∧ childFault q start) ∨
        ∃ done, executeCode code.items (d+1) q.code start = .ok done ∧
          Status caller done args q.output target fields ∧
          ExitPorts.Exact args q.output (Cross q args fields) done ∧
          (Cross q args fields → Preserved caller done) ∧
          Obstacle done q.output err ∧
          back q caller args target fields done = .error err))
  | _ => True

def Located (code : CheckedProcedures) (err : String) : Nat → Nat → ChildProof
  | 0, _, _, _ => False
  | n+1, d, p, s =>
    Access.Verified code (n+1) d p s ∧ executeCode code.items d p.code s = .error err ∧
    ∃ f pre ys,
      ExecutionPrefix p.code pre ∧ Paired code.items d (Access.Verified code n (d+1)) s f pre ys ∧
      (tick f = .error err ∨ popCond f = .error err ∨ err = "LIMIT: 超出解释步数" ∨
       ∃ op, ExecutionPrefix p.code (pre ++ [op]) ∧ CallStack.need op ≤ f.stack.length ∧
         Route code.items d (Access.Verified code n (d+1)) f op ∧
         step code.items d f op = .error err ∧ Cause code n d (Located code err n (d+1)) f err op)

private theorem describe {op ys}
    (h : Access.Verified code (n+1) d p s)
    (ran : Paired code.items d (Access.Verified code n (d+1)) s f pre ys)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (enough : CallStack.need op ≤ f.stack.length)
    (r : Route code.items d (Access.Verified code n (d+1)) f op)
    (failed : step code.items d f op = .error err)
    (ih : ∀ ⦃q start⦄, Access.Verified code n (d+1) q start →
      executeCode code.items (d+1) q.code start = .error err → Located code err n (d+1) q start) :
    Cause code n d (Located code err n (d+1)) f err op := by
  cases op <;> try trivial
  case invoke t args target fields slots =>
    rw [Cause]
    by_cases deep : 128 ≤ d
    · obtain ⟨⟨_,pick,fit⟩,_⟩ := prepare h next ran.walk
      simp only [step,executeOp,pick,fit,↓reduceIte,deep] at failed
      cases failed
      exact .inl ⟨deep,rfl⟩
    have depth := Nat.lt_of_not_le deep
    obtain ⟨q,caller,child,pick,entry,route,proof,during,when⟩ :=
      failure h ran next r failed enough depth
    refine .inr ⟨depth,q,caller,child,pick,entry,route,proof,during,?_⟩
    rcases when with sub|⟨done,ok,bad⟩
    · exact .inl ⟨sub,ih proof sub⟩
    have facts := status h next ran.walk pick entry proof ok
    obtain ⟨⟨_,found,fit⟩,_⟩ := prepare h next ran.walk
    rw [pick] at found
    cases found
    have modes := Route.modes_eq (Bool.and_eq_true_iff.mp fit).1
    have heap := service h next pick modes entry proof ok
    have allow := next.allOps (Access.allowed h.member)
    have valid := (Access.walk Access.reuse ran.walk h.entry.2.1
      (fun _ m => allow _ (List.mem_append_left _ m))).2.valid
    have permit := Access.permit (allow (.invoke t args target fields slots) (by simp))
    obtain ⟨names,stage⟩ := transfer modes entry proof ok facts valid permit
      (Transfer.receivers h.member next) heap bad
    exact .inr ⟨done,ok,facts,names,heap,stage,bad⟩

/-- 不假设实参存在、无别名、堆有效或预算充足。沿真实的直接调用链递归，
    在每一层排除进入前的资源或实参错误，并给出归还时的载荷和只读绑定。 -/
theorem locate (h : Access.Verified code n d p s)
    (failed : executeCode code.items d p.code s = .error err) :
    Located code err n d p s := by
  induction n generalizing d p s with
  | zero => rw [Access.Verified] at h; contradiction
  | succ n ih =>
    obtain ⟨last,ops,ys,path,ran,_,_,_,endRun⟩ := h.path
    rcases endRun with ⟨_,ok,_⟩|⟨_,bad,stop⟩
    · rw [failed] at ok; contradiction
    rw [failed] at bad; cases bad
    rw [Located]
    refine ⟨h,failed,last,ops,ys,path,ran,?_⟩
    cases stop with
    | clock t => exact .inl t
    | test t => exact .inr (.inl t)
    | limit => exact .inr (.inr (.inl rfl))
    | op next size r fail =>
      exact .inr (.inr (.inr ⟨_,next,size,r,fail,
        describe h ran next size r fail (fun _ _ v e => ih v e)⟩))

/-- 源码已通过实际检查时，区分主过程内中断与主体完成后的错误。
    后一情形无需预设 finish 成功，也已排除主帧中的资源残留。 -/
theorem runSource_located {src : SourceText} {trace fuel limit target limits grants}
    {program : Executable} (checked : checkProgram src target limits grants = .ok program)
    (failed : runSource src trace fuel limit target limits grants = .error err) :
    let ps := program.code.items
    let start := initial trace fuel limit program.grants
    program.run trace fuel limit = .error err ∧
    ∃ main, ps.find? (·.name == "main") = some main ∧
       (Located program.code err 128 1 main start ∨
        ∃ t, executeCode ps 1 main.code start = .ok t ∧
          Normal ps 1 (Sound program.code 127 2) main start t ∧
          EmptyStore t ∧ FinalFault t limit err) := by
  rcases Acceptance.runSource_failure failed with bad | ⟨_,same,ran,body⟩
  · rw [checked] at bad; contradiction
  rw [checked] at same
  cases same
  refine ⟨ran,?_⟩
  obtain ⟨main,hit,_,stop⟩ := body
  refine ⟨main,hit,?_⟩
  rcases stop with interrupted|⟨t,ok,normal⟩
  · exact .inl (locate (Access.main_verified hit) interrupted.1)
  exact .inr ⟨t,ok,normal,after_main hit ok ran⟩

end Accord.Run.Entry
