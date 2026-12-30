import Accord.IR.ActiveFrame

/-! 在调用边上传递同一组标签和可能的未激活列。普通值从栈上反向定位，
    写回值从变量取得。未识别的栈前缀不提供标签事实。 -/
namespace Accord.Active

abbrev Args := List (Passing × Nat)

def stackValue (known : Facts) (pushed : List Source) (idx : Nat) : Option Int :=
  match pushed[idx]? with
  | some (.inl k) => known.lookup k
  | some (.inr n) => some n
  | none => none

def scalar (known : Facts) (pushed : List Source) (count : Nat) (m : Passing) (x : Nat) :=
  match m with
  | .value => stackValue known pushed (count-1)
  | .update => known.lookup x
  | _ => none

def values (known : Facts) (pushed : List Source) : Nat → Nat → Args → Facts
  | _,_,[] => []
  | id,n,(m,x)::args =>
    let tail := values known pushed (id+1) (if m == .value then n-1 else n) args
    match scalar known pushed n m x with
    | none => tail
    | some v => (id,v)::tail

def sends (holes : List Nat) : Nat → Args → List Nat
  | _, [] => []
  | i, (m,x)::rest =>
    let tail := sends holes (i+1) rest
    if m.heap && holes.contains x then i::tail else tail

def sentCase (s : State) (args : Args) (c : Case) : Case :=
  { holes := sends (s.holes ++ c.holes) 1 args
    facts := values (s.facts ++ c.facts) s.pushed 1 (args.countP (·.1 == .value)) args }

-- 不包含空列的调用由 initial 中的空行覆盖。
def calls (s : State) : Op → List Call
  | .invoke t args .. =>
    s.cases.filterMap fun c =>
      let row := sentCase s args c
      if row.holes.isEmpty then none else some (t.text,row)
  | _ => []

end Accord.Active
