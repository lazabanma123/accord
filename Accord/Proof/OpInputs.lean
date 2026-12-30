import Accord.Proof.AccessProjection

/-! 同一个前缀既给出实际帧，也能在投影中继续执行下一条操作。
    端口差额在每个要用的名字上为零，所以可以从投影取得真实操作的名字前提。 -/
namespace Accord.Run.Entry
open SHITalgebra Projection Acceptance NameBalance

variable {code : CheckedProcedures} {p : Procedure} {root f : Frame} {n d : Nat}
    {pre : List Op} {op : Op}

/-- 包括尚未成功的下一条操作。调用和本地资源操作共用同一个切分点。 -/
theorem at_action (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f) :
    Access.Valid p.modes f ∧
    ∃ a b ys, Replay.run a op.effects = some (b,ys) ∧
      ∀ i ∈ PortScan.mentioned op, count f i = mark a.frame.env i := by
  have allow := next.allOps (Access.allowed h.member)
  have check := h.entry.1.prepared
  obtain ⟨b,_,ran,_⟩ := next.safe (code.projected _ h.member)
  rw [List.flatMap_append,List.flatMap_singleton] at ran
  obtain ⟨a,_,_,first,one,_⟩ := Replay.cut ran
  have counts := occupancy before
    (fun x mem => CheckedProcedures.handoff_prefix h.member next x (List.mem_append_left _ mem))
    first ((check.ready next).front rfl)
  refine ⟨(Access.walk Access.reuse before h.entry.2.1
    (fun _ m => allow _ (List.mem_append_left _ m))).2.valid,a,_,_,one,?_⟩
  intro i hit
  rw [counts,PortScan.aligned check (fun _ => rfl) next hit,Int.add_zero]

/-- 只说明当前名字的责任重数。占位也占一份，读写实际载荷另需活跃。 -/
def Requires (c : Nat → Int) : Owner.Instr → Prop
  | .create x .. => c x = 0
  | .move x y => x ≠ y ∧ c x = 1 ∧ c y = 0
  | .free x | .read x | .write x _ => c x = 1

private theorem first_req {a b : Replay.Cursor} {act : Owner.Instr} {rest ys} {c : Nat → Int}
    (ran : Replay.run a (act :: rest) = some (b,ys))
    (agree : ∀ i ∈ PortScan.operands act, c i = mark a.frame.env i) : Requires c act := by
  rw [Replay.run] at ran
  obtain ⟨_,head,_⟩ := Option.bind_eq_some_iff.mp ran
  have ok := Owner.Frame.advance_iff.mp head
  unfold Owner.evalWith at ok
  obtain ⟨⟨_,_⟩,lo,_⟩ := Option.bind_eq_some_iff.mp ok
  cases act with
  | move x y =>
    cases src : a.frame.env x <;> cases dst : a.frame.env y <;>
      simp [Replay.select,Owner.lower,Owner.resolve,src,dst] at lo
    refine ⟨fun eq => ?_,?_,?_⟩
    · subst y; rw [src] at dst; contradiction
    · rw [agree x (by simp [PortScan.operands])]; simp [mark,src]
    · rw [agree y (by simp [PortScan.operands])]; simp [mark,dst]
  | create x _ _ | free x | read x | write x _ =>
    simp only [Requires]
    rw [agree x (by simp [PortScan.operands])]
    cases v : a.frame.env x <;>
      simp [Replay.select,Owner.lower,Owner.resolve,v,mark] at lo ⊢

/-- 同一条计算指令的几个资源动作按顺序发生。以初始重数和该指令内部已执行
    动作的净变化来判断下一步。没有假设整条指令已经执行。 -/
def LocalInputs (f : Frame) (op : Op) :=
  ∀ left act right, op.effects = left ++ act :: right →
    Requires (fun i => count f i + net i left) act

theorem local_inputs (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [op]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f)
    (basic : ordinary op) (real : ports op = []) :
    Access.Valid p.modes f ∧ LocalInputs f op := by
  obtain ⟨valid,_,_,_,run,same⟩ := at_action h next before
  refine ⟨valid,?_⟩
  intro left act right eq
  rw [eq] at run
  obtain ⟨_,_,_,first,last,_⟩ := Replay.cut run
  apply first_req last
  intro i used
  have seen : PortScan.mentioned op = op.effects.flatMap PortScan.operands := by
    cases op <;> first | rfl | contradiction
  rw [replay first,same]
  rw [seen,eq]
  exact List.mem_flatMap.mpr ⟨act,by simp,used⟩

theorem mem_inputs {i : Owner.Instr} {label : String}
    (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [.mem i label]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f) :
    Access.Valid p.modes f ∧ Requires (count f) i := by
  obtain ⟨valid,needs⟩ := local_inputs h next before rfl rfl
  exact ⟨valid,by simpa [net] using needs [] i [] rfl⟩

end Accord.Run.Entry
