import SHITalgebra.Derived.L1.L1TakeLast

/-! 容器从调用点的资源表开始。检查所有 pop 出口，具体轨迹按输入实例化。
    内部名字在局部清理后消失，只有根和显式取出的末元能进入后段。 -/
namespace SHITalgebra.L1.UnifiedContainer
open Owner Creation
open RecGrow (Layout Ready)
open Unwind (Context)
open TakeLast (Input ReadyIn exitNames moved)

variable {l : Layout} {s p : Slot} {st : State} {ns : List Name} {f : E.State}
  {b : RecUse.Body}

-- 复用独立模型的操作。setup 和返回包由外层语句提供。
def take (l : Layout) (slot : Slot) : TakeLast.Program := ⟨l,[],slot,.plain⟩

def Valid (l : Layout) (st : State) (ns : List Name) (b : RecUse.Body) :=
  Ready l st ns ∧ RecUse.valid l st [] b = true

instance (l : Layout) (st : State) (ns : List Name) (b : RecUse.Body) :
    Decidable (Valid l st ns b) := by
  unfold Valid
  infer_instance

theorem session (ctx : Context st ns f) (ok : Valid l st ns b) (vs : List Nat) :
    ∃ g, Context (moved l st) (ns ++ [l.ret]) g ∧
      f.advance (RecUse.code l vs b) = some g := by
  obtain ⟨_,_,src⟩ := ok.1.2.2.2.2.2.2.2
  have vacant := ok.1.2.2.2.2.1
  have transferOK : scan st [.move l.box l.ret] = some (moved l st) := by
    simp [scan,step,History.record,Event.instr,move_unchanged Table.step st.table src vacant,moved]
  obtain ⟨g,after,_⟩ := Unwind.enter ctx transferOK
  obtain ⟨u,advance,env,_⟩ := RecUse.collapsed ctx ok.1 ok.2 vs
  have eq : u = g := Frame.same_frame (env.trans after.env.symm) (by simp)
  exact ⟨g,after,eq ▸ advance⟩

-- 空输入也要检查成功臂。该臂用单个占位值产生相同的出口表。
def success : Input → Input
  | .empty => .last [] 0
  | .last vs v => .last vs v

theorem success_tag (i : Input) : (success i).tag = .ok := by cases i <;> rfl

theorem taken (ctx : Context st ns f) (ok : ReadyIn l s st ns)
    (src : st.env l.box = some p) (i : Input) :
    ∃ g, Context (TakeLast.summary (take l s) st p i.tag) (exitNames l ns) g ∧
      f.advance (TakeLast.code (take l s) i) = some g := by
  obtain ⟨g,out,step,_⟩ := TakeLast.concrete (u := take l s) ctx ok src i
  exact ⟨g,out,step⟩

private theorem erased (xs : List Name) : Resume.source (xs.map Instr.free) = [] := by
  induction xs <;> simp_all [Resume.source]

theorem session_source (l : Layout) (vs : List Nat) (b : RecUse.Body) :
    Resume.source (RecUse.code l vs b) = (RecUse.events l vs b).map Event.instr := by
  rw [RecUse.code,Resume.source_append,Resume.source_events,erased,List.append_nil]

theorem take_source (l : Layout) (s : Slot) (i : Input) :
    Resume.source (TakeLast.code (take l s) i) =
      (TakeLast.events (take l s) i).map Event.instr := by
  cases i <;> simp only [TakeLast.code,TakeLast.events,RecGrow.code,RecGrow.release,
    Resume.source_append,Resume.source_events,erased,List.append_nil]

end SHITalgebra.L1.UnifiedContainer
