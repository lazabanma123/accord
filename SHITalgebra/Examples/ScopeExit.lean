import SHITalgebra.Derived.Algebra.ScopeExit

namespace SHITalgebra.Owner.ScopeExit

namespace Tests
private def probe (body : List Instr) (locals : List Name) := do
  let s ← run body
  let (e,h) ← close locals s
  return (e 1, e 2, h.data 8, h.epoch 8)

#guard probe [.create 1 8 7] [1,1] == some (none,none,none,1)
#guard probe [.create 1 8 7,.move 1 2] [1] == some (none,some 8,some 7,0)
#guard probe [.create 1 8 7,.move 1 2] [1,2] == some (none,none,none,1)

private def test (p q : List Instr) :=
  let a := perform p
  let b := perform q
  let s := (empty,({} : Heap))
  ((Contract.seq (scope [1] a) (scope [1] b) s).isSome,
    (scope [1] (Contract.seq a b) s).isSome)

#guard test [.create 1 8 7] [.read 1] == (false,true)
#guard test [.create 1 8 7,.move 1 2] [.read 2] == (true,true)
#guard test [.create 1 8 7] [.create 1 8 9] == (true,false)

-- 先清理再交接的错误写法。故意省略原入口检查。
private def unguarded (e : Env) (xs : List Name) :=
  lower e (cleanup e (xs.map (swap 1 2)) ++ [.move 1 2])
private def src := put empty 1 (some 8)
private def busy := put src 2 (some 9)
private def holds (a : Option (Env × List Op)) :=
  a.map fun (e,ops) => (e 1,e 2,ops.length)

#guard holds (Return.stage src 1 2 [1]) == some (none,some 8,0)
#guard holds (unguarded src [1]) == some (none,some 8,0)
#guard (Return.stage busy 1 2 [1]).isNone
#guard holds (unguarded busy [1]) == some (none,some 8,1)
#guard (Return.stage src 1 2 [2]).isNone
#guard (Return.stage empty 1 2 []).isNone
#guard (Return.stage src 1 1 [1]).isNone

-- 1 → 3 → 2，临时名 3 位于外层清理表中。只释放槽 10，保留结果槽 8。
private def nested := Return.via (put src 4 (some 10)) 1 2 [3] [⟨[1,4],3⟩]
#guard holds nested == some (none,some 8,1)
#guard match nested with
  | some (e,[.use (.slot 10) .free]) => e 3 == none && e 4 == none
  | _ => false
end Tests
end SHITalgebra.Owner.ScopeExit
