import SHITalgebra.Examples.ArenaScope

namespace SHITalgebra.ArenaScopeTests
open Arena

def cfg : Config := ⟨0, 32⟩
def setup : List Event := [.alloc 1 7 8 8, .use (.slot 1) (.bind 9)]
def entry := Arena.run cfg (start cfg) setup
def body : List Event := [.alloc 2 11 16 8, .use (.slot 2) (.bind 7),
  .use (.ref 7) (.write 42), .use (.ref 7) .read,
  .use (.ref 9) (.write 99), .use (.ref 9) .read]
def compileBody (xs : List Event) := entry >>= fun (a, _) => Arena.Scope.check cfg a xs

def observe (n : Nat) := do
  let (a, pre) ← entry
  let ops ← Arena.Scope.check cfg a body
  let h ← SHITalgebra.run (Storage.erase pre)
  let (last, code) ← Arena.Scope.cycles cfg a body n
  let k ← execute Heap.step h code
  let plain := Untagged.iterate ops (Untagged.strip h) n
  return (last.cursor, last.generation, last.store.slots, k.data 1, k.epoch 1, k.data 2,
    k.epoch 2, k.lookup (.ref 9), k.lookup (.ref 7), plain.data 1)

example : observe 0 = some (8, 0, [1], some 7, 0, none, 0, some 1, none, 7) := by rfl
example : observe 1 = some (8, 0, [1], some 99, 0, none, 1, some 1, none, 99) := by rfl
example : observe 5 = some (8, 0, [1], some 99, 0, none, 5, some 1, none, 99) := by rfl

-- 只回收本轮分配，含零长度块。容量计算从已有游标开始。
example : compileBody [.alloc 2 0 24 8, .alloc 3 0 0 1] =
    some [.create 2 0, .create 3 0, .use (.slot 3) .free, .use (.slot 2) .free] := by rfl
example : compileBody [.alloc 2 0 25 8] = none := by rfl
example : compileBody [.alloc 1 0 8 8] = none := by rfl
example : compileBody [.use (.slot 1) (.write 11)] =
    some [.use (.slot 1) (.write 11)] := by rfl
example : compileBody [.use (.slot 1) .free, .alloc 1 7 8 8] = none := by rfl
example : compileBody [.alloc 2 0 8 8, .use (.slot 2) (.bind 9)] = none := by rfl
example : compileBody [.use (.slot 1) (.bind 8)] = none := by rfl

def reuse := do
  let (a, _) ← entry
  let _ ← Arena.Scope.check cfg a body
  let (last, _) ← Arena.Scope.cycles cfg a body 5
  Arena.Scope.check cfg last [.alloc 2 0 16 8, .use (.ref 7) .read]
example : reuse = none := by rfl

-- 清空后照原样重建，游标、活槽、别名相同，长期槽的世代却已改变。
def replaceAll := Event.reset :: setup
def replaced := do
  let (a, pre) ← entry
  let (b, tr) ← Arena.run cfg a replaceAll
  let k ← SHITalgebra.run (Storage.erase (pre ++ tr))
  return (b.cursor, b.store.slots, k.lookup (.ref 9), k.data 1, k.epoch 1)
example : replaced = some (8, [1], some 1, some 7, 1) := by rfl
example : compileBody replaceAll = none := by rfl

end SHITalgebra.ArenaScopeTests
