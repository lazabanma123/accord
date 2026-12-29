import SHITalgebra.Derived.L1.L1UnifiedProgram
import SHITalgebra.Derived.Storage.ReturnView
import SHITalgebra.Derived.Data.ReplaceTree

/-! 已解析的返回视图和整体替换只产生已有的 Body。进入同一权限、窗口与清理检查。 -/
namespace SHITalgebra.L1.Forms
open Owner Unified
open ReturnView (Summary inferView mergeViews)
open Aggregate (Value leaves)

structure ViewCall where
  layout : E.Dep.Flow.Views.Layout
  roots : List (Name × Nat)
  args : List Nat := []
  scratch : Name
  outputs : List Name
  use : SharedView.Code
  -- 从外向内的分支路径，条件名须在调用点可读。
  test : List Bool → Name

-- 内部拆分名不能出现在调用者的使用代码中，尤其不能绕过返回切片的界限。
def hidden (z : Name) : SharedView.Code → Bool
  | .skip => true
  | .access x .. => x != z
  | .seq a b => hidden z a && hidden z b
  | .share x y _ _ a => x != z && y != z && hidden z a
  | .split x ps a => x != z && ps.all (fun part => part.1 != some z) && hidden z a

-- 用整个根的一段建立临时名字。Split.install 要求各段恰好耗尽真实块。
def ViewCall.site (c : ViewCall) (s : Summary) : Option UnifiedViews.Site := do
  guard (hidden c.scratch c.use && !c.outputs.contains c.scratch)
  let (root,size) ← c.roots[s.origin]?
  let env := SharedView.start c.scratch ⟨0,size,0⟩
  let scope ← ReturnView.instantiate env (c.roots.map fun _ => c.scratch)
    c.args c.outputs c.use s
  return ⟨c.layout,{root,parts := [(some c.scratch,size)],body := scope}⟩

def leaf (c : ViewCall) (rest : Unified.Body) (env : Name → Option Nat)
    (b : ReturnView.Body) : Option (List Summary × Unified.Body) := do
  let [s] ← inferView env b | none
  return ([s],.view (← c.site s) rest)

-- 保留原分支和每个来源的区间。合并摘要只用于检查，绝不按摘要顺序执行两个窗口。
def expand (c : ViewCall) (rest : Unified.Body) (env : Name → Option Nat)
    (path : List Bool) : ReturnView.Body → Option (List Summary × Unified.Body)
  | .aliasOf dst src tail => expand c rest (put env dst (env src)) path tail
  | .localBuffer dst tail => expand c rest (put env dst none) path tail
  | .shared s => leaf c rest env (.shared s)
  | .exclusivePair a b => leaf c rest env (.exclusivePair a b)
  | .branch a b => do
    let (ls,l) ← expand c rest env (path ++ [true]) a
    let (rs,r) ← expand c rest env (path ++ [false]) b
    return (← mergeViews ls rs,.branch (c.test path) l r)

variable {c : ViewCall} {rest out : Unified.Body} {env : Name → Option Nat}
  {path : List Bool} {b : ReturnView.Body} {ss : List Summary}

private theorem one (ok : leaf c rest env b = some (ss,out)) : inferView env b = some ss := by
  obtain ⟨xs,h,more⟩ := Option.bind_eq_some_iff.mp ok
  match xs with
  | [] | _ :: _ :: _ => contradiction
  | [s] =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq; exact h

theorem sources (ok : expand c rest env path b = some (ss,out)) :
    inferView env b = some ss ∧ ∀ s ∈ ss, ∃ x, env x = some s.origin := by
  suffices h : inferView env b = some ss from
    ⟨h,fun _ m => ReturnView.origin_from_entry h m⟩
  induction b generalizing env path ss out with
  | aliasOf _ _ _ ih | localBuffer _ _ ih => exact ih ok
  | shared | exclusivePair => exact one ok
  | branch a b ih jh =>
    obtain ⟨⟨ls,l⟩,first,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨rs,r⟩,last,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,merged,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    simp [inferView,ih first,jh last,merged]

-- 先把新树构造在临时名字上。空函数取得旧树并在退出时清理，最后才恢复目标名字。
def replace (old : Value) (rhs : ReplaceTree.Plan) (dst : Value)
    (rest : Unified.Body) : Option Unified.Body := do
  guard ((leaves rhs.value).Perm (rhs.build.map ReplaceTree.Init.name))
  let fs ← Unwind.connect rhs.value dst
  return .step (rhs.build.map ReplaceTree.Init.event)
    (.direct {owned := old} (.step (fs.map fun (x,y) => .move x y) rest))

theorem replacement {old dst : Value} {rhs : ReplaceTree.Plan}
    (ok : replace old rhs dst rest = some out) :
    (leaves rhs.value).Perm (rhs.build.map ReplaceTree.Init.name) ∧
    ∃ fs : List (Name × Name), fs.map Prod.fst = leaves rhs.value ∧ fs.map Prod.snd = leaves dst ∧
      out = .step (rhs.build.map ReplaceTree.Init.event)
        (.direct {owned := old} (.step (fs.map fun (x,y) => .move x y) rest)) := by
  obtain ⟨_,gate,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨fs,link,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  refine ⟨?_,fs,(Unwind.connected link).1,(Unwind.connected link).2,rfl⟩
  unfold guard at gate
  split at gate
  · assumption
  · contradiction

end SHITalgebra.L1.Forms
