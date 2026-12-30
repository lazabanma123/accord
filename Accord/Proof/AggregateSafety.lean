import Accord.Proof.AggregateSafetyCells

/-! 聚合指令的真实执行与 E 回放。名字承担责任，物理身份允许只读形参重合。
    每个名字都记端口差额，当前交接的名字在两端没有差额。 -/
namespace Accord.Run.AggregateSafety
open SHITalgebra Projection NameBalance Acceptance

variable {root last f g : Frame} {a b : Replay.Cursor} {i : Nat}
    {code : CheckedProcedures} {n d : Nat} {p : Procedure}
    {ops pre post : List Op} {op : Op} {ys : List Owner.Instr}

def Relevant : Op → Prop
  | .elements .. | .seal .. | .openCell .. => True
  | _ => False

def Transfer (f g : Frame) (a b : Replay.Cursor) : Op → Prop
  | .elements k _ => BufferProof.Effect f g k ∧ BufferProof.Projected a.frame b.frame k
  | .seal box fields => Sealed f g box fields
  | .openCell box fields _ => Opened f g box fields
  | _ => False

def Corresponds (f : Frame) (a : Replay.Cursor) (i : Nat) :=
  Reflects f a i ∧ ∀ u, a.frame.env i = some u →
    a.frame.table.live u ∧ Access.Image a f u (Access.identityAt f i)

structure State (p : Procedure) (root : Frame) (pre : List Op)
    (f : Frame) (a : Replay.Cursor) : Prop where
  tracked : Tracked root f
  valid : Access.Valid p.modes f
  counts : ∀ i, count f i = mark a.frame.env i + offset root {} pre i

theorem State.image (h : State p root pre f a) (aligned : offset root {} pre i = 0) :
    Corresponds f a i := by
  have same : Reflects f a i := reflects (by rw [h.counts,aligned,Int.add_zero])
  exact ⟨same, fun u name => ⟨(a.frame.owns.cover u).mpr ⟨i,name⟩,i,name,same,rfl⟩⟩

structure Certificate (p : Procedure) (root : Frame) (pre : List Op)
    (op : Op) (f g : Frame) (a b : Replay.Cursor) : Prop where
  before : State p root pre f a
  after : State p root pre g b
  keeps : Access.Keeps p.modes f g
  exactPorts : op.exactHandoff
  steps : Steps f g op.effects
  transfer : Transfer f g a b op
  aligned : ∀ i ∈ PortScan.mentioned op, offset root {} pre i = 0

theorem Certificate.images (h : Certificate p root pre op f g a b)
    (used : i ∈ PortScan.mentioned op) : Corresponds f a i ∧ Corresponds g b i :=
  ⟨h.before.image (h.aligned i used),h.after.image (h.aligned i used)⟩

theorem at_site (h : Access.Verified code (n+1) d p root)
    (path : ExecutionPrefix p.code (pre ++ op :: post))
    (site : Site code.items d (Access.Verified code n (d+1)) root last pre op post ys f g a b)
    (kind : Relevant op) : Certificate p root pre op f g a b := by
  obtain ⟨before,atOp,_⟩ := Access.at_site h path site
  obtain ⟨us,vs,first,ran,_⟩ := site.replay
  have check := h.entry.1.prepared
  have counts := occupancy site.left
    (fun x mem => CheckedProcedures.handoff_prefix h.member path x (List.mem_append_left _ mem))
    first ((check.ready path).front rfl)
  have basic : ordinary op := by cases op <;> first | rfl | contradiction
  have steps := (site.left.last.local_exact basic site.ran).2 site.ports
  have same : resident op = op.effects := by cases op <;> first | rfl | contradiction
  rw [same] at steps
  refine ⟨⟨site.left.last,before.valid,counts⟩,⟨site.right.first,atOp.valid,?_⟩,
    atOp,site.ports,steps,?_,fun _ used => PortScan.aligned check (fun _ => rfl) path used⟩
  · intro i
    rw [steps i,counts i,replay ran]
    omega
  · have ok := site.ran
    cases op <;> try contradiction
    case elements => exact ⟨site.elements.1,site.elements.2.1⟩
    case «seal» =>
      simp only [step,executeOp,bind_pure] at ok
      exact sealed ok
    case openCell =>
      simp only [step,executeOp,bind_pure] at ok
      exact opened site.left.last ok

theorem locate (h : Access.Verified code (n+1) d p root) (path : ExecutionPrefix p.code ops)
    (run : Paired code.items d (Access.Verified code n (d+1)) root last ops ys)
    (cut : ops = pre ++ op :: post) (kind : Relevant op) :
    ∃ f g a b, Site code.items d (Access.Verified code n (d+1)) root last pre op post ys f g a b ∧
      Certificate p root pre op f g a b := by
  obtain ⟨f,g,a,b,site⟩ := run.locate cut
  rw [cut] at path
  exact ⟨f,g,a,b,site,at_site h path site kind⟩

end Accord.Run.AggregateSafety
