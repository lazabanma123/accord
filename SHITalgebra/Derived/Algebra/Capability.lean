import SHITalgebra.Core.E.Check
import SHITalgebra.Derived.Algebra.KeySet

/-! 用集合核对 E 的分支授权。可执行检查器继续使用列表。 -/
namespace SHITalgebra.E
open Capability (Key)

-- 两臂已经独立通过资源检查。授权覆盖整个分支，当且仅当它分别覆盖两臂。
theorem branch_accepts {l r : Input} {a b : Output}
    (left : assemble l = some a) (right : assemble r = some b) (host : List Key) :
    (check host (.branch l r)).isSome = true ↔
      (check host l).isSome = true ∧ (check host r).isSome = true := by
  have both : assemble (.branch l r) = some (.branch a b) := by
    simp [assemble, left, right]
  rw [accepts both, accepts left, accepts right]
  exact Coverage.covers_append (projection a).needs (projection b).needs host

end SHITalgebra.E
