import SHITalgebra.Derived.Algebra.Reuse

namespace SHITalgebra.E.Dep.Renew
open Owner
open Creation (Event History)

namespace ReuseTests

private def start : Cursor := ⟨Frame.start,[],[]⟩
private def parents : List Cmd :=
  [.event (.root 1 10 0 .allocator), .event (.root 2 20 0 .allocator)]

-- 槽 30 曾是 10 的子分配器。经移交清理后，改由 20 分配普通值。
private def old : List Cmd :=
  [.event (.alloc 3 30 7 .allocator 1), .event (.move 3 4), .free 4]
private def newValue : Cmd := .event (.alloc 5 30 42 .value 2)
private def reuseSlot (tail : List Cmd) := run start (parents ++ old ++ newValue :: tail)

#guard (reuseSlot []).map (fun s => (s.links,s.allocators)) == some ([(30,20)],[20,10])
#guard (reuseSlot [.free 1, .event (.read 5), .free 5, .free 2]).isSome
#guard (reuseSlot [.free 2]).isNone
#guard (reuseSlot [.event (.read 3)]).isNone
#guard (reuseSlot [.event (.read 4)]).isNone
#guard (reuseSlot [.event (.alloc 6 40 0 .value 5)]).isNone
#guard (run start (parents ++ [.event (.alloc 3 30 7 .allocator 1), .free 1])).isNone
#guard (run start (parents ++ [.event (.alloc 3 30 7 .allocator 1), newValue])).isNone

end ReuseTests

end SHITalgebra.E.Dep.Renew
