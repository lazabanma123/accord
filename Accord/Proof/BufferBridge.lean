import Accord.IR.Buffer
import SHITalgebra.Core.Storage.Resize

/-! Resize 的一格是一个元素。具体缓冲区以字节计，用 stride 连接两个尺度。
    这里假设分配器已交付合法且对齐的块，不假设旧块和新块的地址相同。 -/
namespace Accord.Buffer
open SHITalgebra SHITalgebra.Owner

def Realizes (v : Resize.Vec) (base : Nat) (b : Storage.Block)
    (m : Storage.Memory) (stride alignment : Nat) : Prop :=
  ∀ i s, v.cells[i]? = some s →
    v.frame.stack.state.env (base + i) = some s ∧
    (cell b stride i).valid m ∧ (cell b stride i).base % alignment = 0 ∧
    ∀ j, i < j → j < v.cells.length → Storage.Disjoint (cell b stride i) (cell b stride j)

theorem realizes {cfg : Provider.Config} {base stride alignment : Nat} {v : Resize.Vec}
    {b : Storage.Block} {m : Storage.Memory} (ok : Resize.OK cfg base v)
    (alive : b.valid m) (pos : 0 < stride) (align : b.base % alignment = 0)
    (step : stride % alignment = 0) (capacity : v.capacity = b.size / stride) :
    Realizes v base b m stride alignment := by
  intro i s atIndex
  have room := (fits_iff pos).2 (show v.cells.length ≤ b.size / stride by rw [← capacity]; exact ok.bound)
  obtain ⟨init,_⟩ := List.getElem?_eq_some_iff.mp atIndex
  exact ⟨ok.owner i s atIndex, covered alive room init, aligned b stride i alignment align step,
    fun _ lt _ => disjoint b stride lt⟩

-- 验证通过的请求失败时原向量不变。成功时元素序列不变，旧槽退出，
-- 每个元素在目标块上仍然有对应的、互不重叠的字节区间。
theorem resize {cfg : Provider.Config} {base p : Nat} {v : Resize.Vec} {r : Provider.Request}
    (ok : Resize.OK cfg base v) (pass : Resize.validate base v r = some p) :
    ∃ tag u, Resize.resize cfg base v r = some (tag,u) ∧
      match tag with
      | .outOfMemory => u = v
      | .ok => u.cells = v.cells ∧ u.frame.saved v.storage = none ∧
          ∀ (b : Storage.Block) (m : Storage.Memory) (stride alignment : Nat),
            b.valid m → 0 < stride → b.base % alignment = 0 → stride % alignment = 0 → r.size = b.size / stride →
            Realizes u base b m stride alignment := by
  obtain ⟨tag,u,ran,safe,result⟩ := Resize.sound ok pass
  refine ⟨tag,u,ran,?_⟩
  cases tag with
  | outOfMemory => exact result.2
  | ok =>
    obtain ⟨_,_,same,_,size,_,_,_,gone,_⟩ := result
    exact ⟨same,gone,fun _ _ _ _ valid pos align step cap =>
      realizes safe valid pos align step (size.trans cap)⟩

end Accord.Buffer
