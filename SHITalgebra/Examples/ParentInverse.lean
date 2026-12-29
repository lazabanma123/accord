import SHITalgebra.Derived.Algebra.ParentInverse

namespace SHITalgebra.E.Dep.Renew.Reversal
open Owner
open Flow (Balanced)

namespace Tests

def setup : List Cmd :=
  [.event (.root 1 10 0 .allocator),.event (.root 2 20 0 .allocator)]

def child (p : Name) (k : Creation.Kind := .value) (c : Slot := 30) : Cmd :=
  .event (.alloc 3 c 7 k p)

def start : Cursor := (run Flow.emptyState setup).get (by decide)
def viaA : Cursor := (step start (child 1)).get (by decide)
def viaB : Cursor := (step start (child 2)).get (by decide)
def sub : Cursor := (step start (child 1 .allocator)).get (by decide)
def both := Flow.join viaA viaB

-- 相同的精确出口，三种不同入口。用真实后续指令区分父槽和分配资格。
theorem collisions :
    step viaA (.free 3) = some start ∧ step viaB (.free 3) = some start ∧
    step sub (.free 3) = some start ∧ step both (.free 3) = some start := by
  have ok : OK start := (advanced Flow.empty_ok (show run Flow.emptyState setup = some start from rfl)).2
  have a := create_free (i := child 1) (x := 3) (c := 30) (n := 7) (u := viaA) ok rfl rfl
  have b := create_free (i := child 2) (x := 3) (c := 30) (n := 7) (u := viaB) ok rfl rfl
  have k := create_free (i := child 1 .allocator) (x := 3) (c := 30) (n := 7) (u := sub) ok rfl rfl
  exact ⟨a,b,k,(show step both (.free 3) = step viaA (.free 3) from rfl).trans a⟩

def probe (s : Cursor) :=
  ((step s (.free 1)).isSome,(step s (.free 2)).isSome,
    (step s (.event (.alloc 4 40 0 .value 3))).isSome)

#guard probe viaA == (false,true,false)
#guard probe viaB == (true,false,false)
#guard probe sub == (false,true,true)
#guard probe both == (false,false,false)
#guard (run both [.free 3,.free 1,.free 2]).isSome
#guard (run viaA [.event (.move 1 5),.free 3,.event (.alloc 3 30 0 .value 5)]).map
    (fun s => s.links) == some [(30,10)]
#guard (run viaA [.event (.move 1 5),.free 3,child 1]).isNone
#guard (run viaA [.free 3,child 2]).map (fun s => s.links) == some [(30,20)]
#guard (run viaA [.free 3,child 1 .allocator]).map (fun s => s.allocators) == some [30,20,10]
#guard (run viaA [.free 3,child 1 .value 31]).map (fun s => s.frame.env 3) == some (some 31)

theorem joined_example : OK both ∧ (30,10) ∈ both.links ∧ (30,20) ∈ both.links := by
  have a := (stepped (show step start (child 1) = some viaA from rfl)).2.1
  have b := (stepped (show step start (child 2) = some viaB from rfl)).2.1
  exact ⟨Flow.join_ok a b rfl,by decide,by decide⟩

end Tests
end SHITalgebra.E.Dep.Renew.Reversal
