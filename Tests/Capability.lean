import SHITalgebra.Derived.Algebra.Capability

namespace SHITalgebra.E.CapabilitySetTests
private def sample : Input := .branch (.request 5) (.request 6)
#guard (check [6, 5] sample).isSome
#guard (check [5, 5] sample).isNone
#guard (check [6] sample).isNone
#guard (check [5] (.branch (.request 5) (.request 5))).isSome

-- 授权齐全也不能让遗漏清理的分支通过。
#guard (check [5, 6] (.branch (.request 5) (.part (.core (.block [.create 1 1 0]))))).isNone

end SHITalgebra.E.CapabilitySetTests
