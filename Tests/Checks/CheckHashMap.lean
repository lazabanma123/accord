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

private def budgets (src : String) (cases : List (Nat × Int × Nat)) : IO Unit := do
  let program ← IO.ofExcept (checkProgram src)
  for (limit,expected,allocations) in cases do
    let out ← IO.ofExcept (program.run true 1000000 (some limit))
    let created := (out.events.filter fun e => e.startsWith "C " && e != "C heap").size
    let freed := (out.events.filter fun e => e.startsWith "F " && e != "F heap").size
    unless out.value == expected && created == allocations && freed == allocations do
      throw (IO.userError s!"limit={limit}, expected={expected} C=F={allocations}, got {out.value} C={created} F={freed}")

def main : IO Unit := do
  let src ← IO.FS.readFile "Tests/fixtures/hashmap85.ac"
  -- 三块缓冲区。构造、满表增长、显式预留及 Set 的旧配额都不变。
  budgets src ((List.range 7).map fun n =>
    (n, if n < 3 then 44 else if n < 6 then 43 else 42, if n < 6 then n else 18))
  -- 6..9 分别在新桶、键列、传入值封箱、值列迁移时失败。
  budgets (← IO.FS.readFile "Tests/fixtures/hashmap-move.ac") ((List.range 11).map fun n =>
    (n, if n < 6 then 44 else if n < 10 then 43 else 42, if n < 10 then n else 15))
  budgets (← IO.FS.readFile "Tests/fixtures/hashmap-owned.ac") [(6,43,7),(7,43,8),(8,42,9)]
  budgets (← IO.FS.readFile "Tests/fixtures/hashmap-rollback.ac") [(6,42,9)]
  let key := "struct Key { id: i32 } impl Copy for Key {} "
  let eq := "impl Eq for Key { fn equal = a: Key -> b: Key -> Bool { a.id == b.id } }"
  reject (newMap "Key" "i32" key) "Eq Key"
  reject (newMap "Key" "i32" (key ++ eq)) "Hash Key"
  let probe := fun (test : String) => "import std.collections.hashmap;
    fn main = () -> i32 {
      let m = HashMap.try_new(i32, Owned(i32), 1).or_else!({ return -1; });
      let x = heap.new(42);
      let added = m.try_insert(1, x).or_else!({ return -2; }); " ++ test ++ " 42 }"
  reject (probe "let v = m.get(1);") "COPY"
  reject (probe "let n = x.read();") "MOVED"
  reject (probe "let r: ref Owned(i32) = m.lookup(1) else { return -3; }; let old = m.remove(1);") "LOAN_READONLY"
  reject (probe "let r: mut Owned(i32) = m.get_mut(1) else { return -3; }; let n = m.try_reserve(8);") "LOAN_BUSY"
  reject (probe "let r: ref Owned(i32) = m.value_at(0) else { return -3; }; let old = m.remove(1);") "LOAN_READONLY"
  reject (probe "let r: mut Owned(i32) = m.value_at_mut(0) else { return -3; }; let n = m.try_reserve(8);") "LOAN_BUSY"
  reject (probe "let hidden = m.index.buckets;") "HASHMAP_PRIVATE"
  reject (src.replace "hashmap.len(map)" "vec.len(map.values)") "HASHMAP_PRIVATE"
  reject (src.replace "set.len(ids)" "hashmap.len(ids.entries)") "SET_PRIVATE"
  reject "import std.collections.hashmap; fn main = () -> i32 { let b = HashBucket(0, false); 0 }" "HASHMAP_PRIVATE"
  reject "import std.collections.hashmap; fn main = () -> i32 { let p = HashProbe(0, 0, false); 0 }" "HASHMAP_PRIVATE"
  IO.println "HashMap and Set OK: 22 heap budgets and 13 rejections"
