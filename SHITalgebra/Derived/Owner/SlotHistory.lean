import SHITalgebra.Core.Call.Call
import SHITalgebra.Core.E.DepChannel

/-! 整槽指令只通过名字访问槽。固定入口绑定、数据和累加器，
    改写参考世代或别名历史，连失败与否也不受影响。 -/
namespace SHITalgebra.Owner

-- 只在比较结果时丢弃证明用的历史，不改变 Heap.step 本身。
def observeSlots (r : Env × Heap) := (r.1, r.2.data, r.2.acc)

private theorem observe_one (e : Env) (h k : Heap) (data : h.data = k.data)
    (acc : h.acc = k.acc) (i : Instr) :
    (evalWith Heap.step e h [i]).map observeSlots =
    (evalWith Heap.step e k [i]).map observeSlots := by
  cases i with
  | move x y =>
    cases a : e x <;> cases b : e y <;>
      simp [evalWith,lower,resolve,a,b,execute,observeSlots,data,acc]
  | create x s n =>
    cases a : e x <;> cases b : k.data s <;>
      simp [evalWith,lower,resolve,a,execute,Heap.step,observeSlots,data,acc,b]
  | read x | write x _ | free x =>
    cases a : e x with
    | none => simp [evalWith,lower,resolve,a]
    | some s =>
      cases b : k.data s <;>
        simp [evalWith,lower,resolve,a,execute,Heap.step,Heap.lookup,Heap.applyAt,
          observeSlots,data,acc,b]

theorem observe_eval (e : Env) (h k : Heap) (data : h.data = k.data)
    (acc : h.acc = k.acc) (code : List Instr) :
    (evalWith Heap.step e h code).map observeSlots =
    (evalWith Heap.step e k code).map observeSlots := by
  induction code generalizing e h k with
  | nil => simp [evalWith,lower,execute,observeSlots,data,acc]
  | cons i rest ih =>
    have one := observe_one e h k data acc i
    rw [show i :: rest = [i] ++ rest from rfl,eval_append,eval_append]
    cases left : evalWith Heap.step e h [i] <;> cases right : evalWith Heap.step e k [i] <;>
      simp [left,right,observeSlots] at one
    · rfl
    · rename_i u v
      obtain ⟨e₁,h₁⟩ := u
      obtain ⟨e₂,h₂⟩ := v
      obtain ⟨rfl,ds,ac⟩ := one
      exact ih _ _ _ ds ac

-- 原来的边界证明在 h 上给出 Intact。替换堆 k 只要求重放同一条路径。
theorem Call.returned_slots {aliases : List Alias} {f out : Frame aliases} {d : Boundary}
    {p : Nested.Program} {plan : Nested.Plan} {h k : Heap}
    (wf : NoFuture h) (entry : project h = f.table)
    (pass : check f d p = some (out,plan)) (cs : Nested.Schedule)
    (data : k.data = h.data) (acc : k.acc = h.acc) :
    ∃ last, Intact f d h out.env last ∧
      (evalWith Heap.step f.env k (Nested.run plan [cs]).code).map observeSlots =
        some (out.env,last.data,last.acc) := by
  obtain ⟨last,ran,_,_,_,intact⟩ := returned wf entry pass cs
  exact ⟨last,intact,by rw [observe_eval _ _ _ data acc,ran]; rfl⟩

end SHITalgebra.Owner

namespace SHITalgebra.E.Dep.Flow.Channel
open Owner

-- Replay 同时覆盖动作序列和父任务 join 时为遗留消息生成的清理。
theorem Replay.slots {q : Name} {u v : Mailbox.State q} {ops : List Renew.Cmd} {h : Heap}
    (ran : Replay u v ops) (data : h.data = u.heap.data) (acc : h.acc = u.heap.acc) :
    (evalWith Heap.step u.env h (ops.map Renew.Cmd.instr)).map observeSlots =
      some (v.env,v.heap.data,v.heap.acc) := by
  unfold Replay at ran
  rw [observe_eval _ _ _ data acc,ran]
  rfl

end SHITalgebra.E.Dep.Flow.Channel
