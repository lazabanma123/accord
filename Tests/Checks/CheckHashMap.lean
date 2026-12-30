import Accord.Interpreter

/-! lake env lean --run Tests/Checks/CheckHashMap.lean -/
open Accord

private def reject (src expected : String) : IO Unit := do
  match checkSource src with
  | .ok _ => throw (IO.userError s!"expected {expected}, accepted {src}")
  | .error why =>
    unless why.contains expected do throw (IO.userError s!"expected {expected}, got {why}")

private def newMap (k v : String) (decl := "") :=
  "import std.collections.hashmap; " ++ decl ++
  " fn main = () -> i32 { let map = HashMap.try_new(" ++ k ++ ", " ++ v ++ ", 1); 0 }"

def main : IO Unit := do
  let src ← IO.FS.readFile "Tests/fixtures/hashmap85.ac"
  let program ← IO.ofExcept (checkProgram src)
  -- 每张表持有三块缓冲区。前三档在构造中失败，接下来的三档在扩容中失败。
  -- 配额 6 可完成表与集合各自的构造、翻倍和显式扩容，累计创建 18 个缓冲区。
  for limit in [0:7] do
    let expected : Int := if limit < 3 then 44 else if limit < 6 then 43 else 42
    let allocations := if limit < 6 then limit else 18
    let out ← IO.ofExcept (program.run true 1000000 (some limit))
    let created := (out.events.filter fun e => e.startsWith "C " && e != "C heap").size
    let freed := (out.events.filter fun e => e.startsWith "F " && e != "F heap").size
    unless out.value == expected && created == allocations && freed == allocations do
      throw (IO.userError s!"limit={limit}, expected={expected} C=F={allocations}, got {out.value} C={created} F={freed}")
  let key := "struct Key { id: i32 } impl Copy for Key {} "
  let eq := "impl Eq for Key { fn equal = a: Key -> b: Key -> Bool { a.id == b.id } }"
  reject (newMap "Key" "i32" key) "Eq Key"
  reject (newMap "Key" "i32" (key ++ eq)) "Hash Key"
  reject (newMap "i32" "Owned(i32)") "COPY"
  reject (src.replace "hashmap.len(map)" "map.len") "HASHMAP_PRIVATE"
  reject (src.replace "set.len(ids)" "hashmap.len(ids.entries)") "SET_PRIVATE"
  reject "import std.collections.hashmap; fn main = () -> i32 { let b = HashBucket(0, false); 0 }" "HASHMAP_PRIVATE"
  reject "import std.collections.hashmap; fn main = () -> i32 { let p = HashProbe(0, 0, false); 0 }" "HASHMAP_PRIVATE"
  IO.println "HashMap and Set OK: 7 heap budgets and 7 rejections"
