import SHITalgebra.Core.E.DepSource

/-! 作用域内各验各的依赖，汇合后只带出仍存活的子槽对应的边。
共同后段允许读写、移动和释放，暂不引入新实例。 -/
namespace SHITalgebra.E.Dep.Join
open Owner
open Bundle (Links Valid)

variable {l r d : Links} {f g m : State} {xs ys : List Instr} {i : Instr}

def retain (d : Links) (t : Table) : Links := d.filter fun edge => t.live edge.1

theorem retained {c p : Slot} {t : Table} :
    (c,p) ∈ retain (l ++ r) t ↔ ((c,p) ∈ l ∨ (c,p) ∈ r) ∧ t.live c = true := by
  simp only [retain,List.mem_filter,List.mem_append]

def existing : Instr → Bool
  | .create .. => false
  | _ => true

-- 只有移动会改名，使用所有者覆盖性将改名前后的名字还原到同一个槽。
theorem subset (allowed : existing i = true) (step : f.advance [i] = some g) :
    ∀ s, g.table.live s = true → f.table.live s = true := by
  intro s live
  obtain ⟨z,bound⟩ := (g.owns.cover s).mp live
  apply (f.owns.cover s).mpr
  have ran := Frame.advance_iff.mp step
  obtain ⟨⟨e,ops⟩,lo,more⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨⟨env,us⟩,res,rest⟩ := Option.bind_eq_some_iff.mp lo
  simp [lower] at rest
  obtain ⟨rfl,rfl⟩ := rest
  generalize eqEnv : g.env = env' at res bound
  cases i with
  | create => contradiction
  | move x y =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp res
    split at ok
    · cases ok; exact ⟨swap x y z,bound⟩
    · contradiction
  | free x =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp res
    cases eq
    by_cases same : z = x
    · simp [put,same] at bound
    · exact ⟨z,by simpa [put,same] using bound⟩
  | read | write =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp res
    cases eq
    exact ⟨z,bound⟩

-- 静态检查只携带 retain 后的边，证明可恢复对原始边表的结论。
theorem restore {t : Table} (below : ∀ s, f.table.live s = true → t.live s = true)
    (old : xs.all existing = true) (ok : scan (retain d t) f xs = some g) :
    scan d f xs = some g := by
  induction xs generalizing f with
  | nil => exact ok
  | cons i xs ih =>
    obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    simp only [List.all_cons,Bool.and_eq_true] at old
    have sub := fun s h => below s (subset old.1 first s h)
    split at rest
    case isFalse => contradiction
    rename_i gate
    have valid : Valid d u.table := by
      intro c p edge live
      exact (Bundle.valid_iff _ _).mp gate (List.mem_filter.mpr ⟨edge,sub c live⟩) live
    simp [scan,first,(Bundle.valid_iff _ _).mpr valid,ih sub old.2 rest]

theorem weaken (sub : ∀ e ∈ l, e ∈ d) (ok : scan d f xs = some g) :
    scan l f xs = some g :=
  scan_weaken (fun _ _ edge => .parent .self (sub _ edge)) ok

structure Body where
  init : Plan
  yes : Plan
  no : Plan
  tail : List Instr

def Body.plan (b : Body) : Plan :=
  .seq b.init (.seq (.branch b.yes b.no) (.block b.tail))

def Body.path (b : Body) (side : Bool) : Plan :=
  .seq b.init (.seq (if side then b.yes else b.no) (.block b.tail))

-- 检查初始段一次，按分支检查至清理结束，后段只检查一次。
def prepare (l r : Links) (b : Body) : Option State := do
  guard ((l ++ r).all fun e => e.1 != e.2)
  let start ← walk (l ++ r) b.init Frame.start
  let mid ← choice (walk l b.yes) (walk r b.no) start.out
  guard (Bundle.valid (l ++ r) mid.out.table)
  return mid.out

def inspect (l r : Links) (b : Body) : Option Links := do
  guard (b.tail.all existing)
  let mid ← prepare l r b
  let remaining := retain (l ++ r) mid.table
  let _ ← scan remaining mid b.tail
  return remaining

variable {b : Body} {full : Bool} {side : Bool}

structure Checked (l r keep : Links) (b : Body) (start mid : State) : Prop where
  init : Pass (walk (l ++ r) b.init) Frame.start start
  yes : Pass (walk l b.yes) start mid
  no : Pass (walk r b.no) start mid
  live : Valid (l ++ r) mid.table
  exactEdges : keep = retain (l ++ r) mid.table
  tail : ∃ out, scan (l ++ r) mid b.tail = some out

theorem checked (ok : inspect l r b = some d) : ∃ start mid, Checked l r d b start mid := by
  obtain ⟨_,old,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,pre,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨last,tail,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pre
  obtain ⟨start,init,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨mid,arms,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,live,out⟩ := Option.bind_eq_some_iff.mp more
  cases out
  obtain ⟨yes,no⟩ := pass_choice (a := walk l b.yes) (b := walk r b.no)
    (f := start.out) (g := mid.out) ⟨mid,arms,rfl⟩
  exact ⟨start.out,mid.out,⟨start,init,rfl⟩,yes,no,(Bundle.valid_iff _ _).mp
    (by simpa [guard] using live),rfl,last,
    restore (fun _ => id) (by simpa [guard] using old) tail⟩

theorem select_path (seen : Observe b.plan xs full) :
    ∃ i, Observe (b.path i) xs full := by
  cases seen with
  | first pre => exact ⟨true,.first pre⟩
  | next init rest =>
    cases rest with
    | first cut =>
      cases cut with
      | left h => exact ⟨true,.next init (.first h)⟩
      | right h => exact ⟨false,.next init (.first h)⟩
    | next done tail =>
      cases done with
      | left h => exact ⟨true,.next init (.next h tail)⟩
      | right h => exact ⟨false,.next init (.next h tail)⟩

-- 从头到尾使用所选分支原有的全部依赖复验一条路径。这里不假设另一臂的局部资源存在。
theorem path_scan (ok : inspect l r b = some d) (seen : Observe (b.path side) xs full) :
    ∃ u, scan (if side then l else r) Frame.start xs = some u := by
  obtain ⟨start,mid,proof⟩ := checked ok
  let edges := if side then l else r
  have sub : ∀ e ∈ edges, e ∈ l ++ r := by
    cases side
    · exact fun _ => List.mem_append_right _
    · exact fun _ => List.mem_append_left _
  have arm : Pass (walk edges (if side then b.yes else b.no)) start mid := by
    cases side
    · exact proof.no
    · exact proof.yes
  cases seen with
  | first pre =>
    obtain ⟨u,pass,_⟩ := walk_sound proof.init pre
    exact ⟨u,weaken sub pass⟩
  | next init rest =>
    obtain ⟨u,pass,last⟩ := walk_sound proof.init init
    have first : scan edges Frame.start _ = some start := (last rfl) ▸ weaken sub pass
    rw [scan_append,first]
    cases rest with
    | first pre =>
      obtain ⟨v,done,_⟩ := walk_sound arm pre
      exact ⟨v,done⟩
    | next done tail =>
      obtain ⟨v,step,eq⟩ := walk_sound arm done
      obtain ⟨out,finish⟩ := proof.tail
      have next : Pass (block edges b.tail) mid out := by
        unfold Pass block
        split
        · rename_i impossible
          rw [weaken sub finish] at impossible
          contradiction
        · rename_i w success
          rw [weaken sub finish] at success
          cases success
          exact ⟨_,rfl,rfl⟩
      obtain ⟨last,final,_⟩ := walk_sound (q := .block b.tail) next tail
      exact ⟨last,by simp [scan_append,step,eq rfl,final,edges]⟩

theorem path_prefix {ys : List Instr} (ok : inspect l r b = some d)
    (seen : Observe (b.path side) xs full) (pre : ys <+: xs) :
    ∃ e k, Owner.run ys = some (e,k) ∧ OwnOK e (project k) ∧ NoFuture k ∧
      Valid (if side then l else r) (project k) := by
  obtain ⟨_,pass⟩ := path_scan ok seen
  obtain ⟨tail,rfl⟩ := pre
  rw [scan_append] at pass
  obtain ⟨u,first,_⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨advance,live⟩ := scanned first
  have wf : NoFuture {} := by intro a r gen hit; cases hit
  obtain ⟨owns,k,ran,proj,safe⟩ := Owner.sound wf empty_ok (Frame.advance_iff.mp advance)
  exact ⟨_,k,ran,proj.symm ▸ owns,safe,proj.symm ▸ live (by intro c p _ live; contradiction)⟩

-- 分支选择对整段观察固定，包括分支内部和调用返回后的所有截断位置。
theorem prefix_sound (ok : inspect l r b = some d) (seen : Observe b.plan xs full) :
    ∃ i, Observe (b.path i) xs full ∧ ∀ ys, ys <+: xs →
      ∃ e k, Owner.run ys = some (e,k) ∧ OwnOK e (project k) ∧ NoFuture k ∧
        Valid (if i then l else r) (project k) := by
  obtain ⟨i,path⟩ := select_path seen
  exact ⟨i,path,fun _ => path_prefix ok path⟩

-- E 先检查程序及出口，依赖检查直接读取生成的计划。
def check (l r : Links) (p : Program) : Option (Body × Links) := do
  let .seq init (.seq (.branch a b) (.block tail)) ← E.Program.check p | none
  let body : Body := ⟨init,a,b,tail⟩
  let keep ← inspect l r body
  return (body,keep)

variable {p : Program}

theorem verified (ok : check l r p = some (b,d)) :
    E.Program.check p = some b.plan ∧ inspect l r b = some d := by
  obtain ⟨q,base,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨base,pass⟩
  · contradiction

theorem closed (ok : check l r p = some (b,d)) (seen : Observe b.plan xs true) :
    Owner.ClosedRun xs :=
  E.Program.closed (verified ok).1 seen


-- 在共同后段的任一截断处，可同时恢复两个分支原有的依赖结论。
theorem Checked.common {start mid : State} {h : Heap} (proof : Checked l r d b start mid)
    (wf : NoFuture h) (entry : project h = mid.table) (pre : ys <+: b.tail) :
    ∃ e k, evalWith Heap.step mid.env h ys = some (e,k) ∧ NoFuture k ∧
      Valid l (project k) ∧ Valid r (project k) := by
  obtain ⟨_,pass⟩ := proof.tail
  obtain ⟨tail,split⟩ := pre
  rw [← split,scan_append] at pass
  obtain ⟨u,first,_⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨advance,live⟩ := scanned first
  have typed := Frame.advance_iff.mp advance
  rw [← entry] at typed
  obtain ⟨_,k,ran,proj,safe⟩ := Owner.sound wf (entry.symm ▸ mid.owns) typed
  have valid : Valid (l ++ r) (project k) := proj.symm ▸ live proof.live
  exact ⟨_,k,ran,safe,fun _ _ edge => valid (List.mem_append_left _ edge),
    fun _ _ edge => valid (List.mem_append_right _ edge)⟩

end SHITalgebra.E.Dep.Join

namespace SHITalgebra.E.Dep
open Owner
open Bundle (Links)

-- 用已有的内层作用域表示较晚建立的所有者，让它先交接或清理。
-- 对移动后打乱了依赖顺序的情况，仍须验证实际生成的释放指令。
def Arm.scoped (a : Arm) : ScopeStack.Path :=
  a.ops.foldr (fun event rest => .enter [event.instr] rest) (.give a.result)

namespace BranchCall

def scopedProgram (b : BranchCall) : Program :=
  .seq (.block (b.setup.map Creation.Event.instr))
    (.seq (.branch (.call .plain b.ret b.yes.scoped [] b.excl)
      (.call .plain b.ret b.no.scoped [] b.excl)) (.block b.tail))

def checkScoped (b : BranchCall) : Option (Join.Body × Links) := do
  let (l,r) ← b.inferEach
  Join.check l r b.scopedProgram

variable {b : BranchCall} {body : Join.Body} {keep : Links}

theorem scoped_checked (ok : b.checkScoped = some (body,keep)) :
    E.Program.check b.scopedProgram = some body.plan ∧
      ∃ l r, SeparateSources b l r ∧ Join.inspect l r body = some keep := by
  obtain ⟨⟨l,r⟩,src,pass⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨base,valid⟩ := Join.verified pass
  exact ⟨base,l,r,inferred_each src,valid⟩

theorem scoped_prefix {xs : List Instr} {full : Bool} (ok : b.checkScoped = some (body,keep))
    (seen : Observe body.plan xs full) :
    ∃ l r i, SeparateSources b l r ∧ Observe (body.path i) xs full ∧
      ∀ ys, ys <+: xs → ∃ e k, Owner.run ys = some (e,k) ∧ OwnOK e (project k) ∧
        NoFuture k ∧ Bundle.Valid (if i then l else r) (project k) := by
  obtain ⟨_,l,r,src,pass⟩ := scoped_checked ok
  obtain ⟨i,path,all⟩ := Join.prefix_sound pass seen
  exact ⟨l,r,i,src,path,all⟩

end BranchCall
end SHITalgebra.E.Dep
