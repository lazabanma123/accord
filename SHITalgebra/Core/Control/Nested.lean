import SHITalgebra.Core.Control.Target

/-! 任意有限嵌套的二臂循环。检查时按词法层构造跳转，执行时只选择分支。
每个循环可以有多轮，每臂可以有多个顺序出现的子循环。 -/
namespace SHITalgebra.Owner.Nested
open Target

inductive Tree where
  | leaf (arm : Arm)
  | loop (init test : List Instr) (arms : Bool → Tree) (rest : Tree)

abbrev Program := Shape Tree

-- 内层建立判断点之前执行 entry；后段在条件为假或 break 时执行。
inductive Plan where
  | leading (code : List Instr) (rest : Plan)
  | leaf (arm : Arm)
  | loop (entry : List Instr) (arms : Bool → Plan) (rest : Plan)

-- 每轮为所选臂中的各个子循环依次提供选择。未提供的循环条件默认为假。
inductive Schedule where
  | done
  | round (choice : Bool) (children : List Schedule) (more : Schedule)

def prepend (xs : List Instr) (a : Arm) : Arm := ⟨xs ++ a.code,a.dest⟩

def rounds (arm : Bool → List Schedule → Arm) : Schedule → Arm
  | .done => ⟨[],.stop⟩
  | .round b children more =>
    let a := arm b children
    match a.dest with
    | .again => prepend a.code (rounds arm more)
    | .stop | .caller _ => a

def run : Plan → List Schedule → Arm
  | .leading xs rest, ss => prepend xs (run rest ss)
  | .leaf a, _ => a
  | .loop entry arms rest, ss =>
    let ended := rounds (fun b => run (arms b)) (ss.headD .done)
    match ended.dest with
    | .caller _ => prepend entry ended
    | _ => prepend (entry ++ ended.code) (run rest (ss.drop 1))

-- 到各目标的代表路径只参与检查。同一入口下用有限差分比较出口。
structure Context where
  atNode : List Instr
  atHead : List Instr
  atCaller : List Instr
  test : List Instr
  current : List Name
  parents : List (List Name)
  ret : Name

def Context.push (c : Context) (init test : List Instr) : Context :=
  let path := c.atNode ++ (init ++ test)
  { c with
    atNode := path, atHead := path, test, current := [],
    parents := (bindings (init ++ test) ++ c.current) :: c.parents }

-- 内层判断点也是退出点。后段恢复父目标，保留进入内层前创建的名字。
def Context.resume (c : Context) (init test : List Instr) : Context :=
  { c with
    atNode := c.atNode ++ (init ++ test),
    current := bindings (init ++ test) ++ c.current }

variable {aliases : List Alias} {f h k start : Frame aliases} {c : Context}

def build (f : Frame aliases) (c : Context) : Tree → Option Plan
  | .leaf a => do
    let here ← f.advance c.atNode
    let code ← leaveTo c.test c.parents.flatten c.ret here.env a.code
      (bindings a.code ++ c.current) a.dest
    guard (agrees f (some (c.atNode ++ code)) (a.dest.select c.atHead c.atCaller))
    return .leaf ⟨code,a.dest⟩
  | .loop init test arms rest => do
    let child := c.push init test
    let _ ← f.advance child.atHead
    let left ← build f child (arms true)
    let right ← build f child (arms false)
    let after ← build f (c.resume init test) rest
    return .loop (init ++ test) (fun b => if b then left else right) after

def root (p : Program) (tail : List Instr) : Context :=
  { atNode := p.entry ++ p.before, atHead := p.entry, atCaller := p.entry ++ tail,
    test := p.test, current := bindings p.before, parents := [bindings p.entry], ret := p.ret }

def check (f : Frame aliases) (p : Program) : Option (Frame aliases × Plan) := do
  let head ← f.advance p.entry
  let tail ← finish p head.env
  let out ← head.advance tail
  let _ ← head.advance p.before
  let left ← build f (root p tail) (p.arms true)
  let right ← build f (root p tail) (p.arms false)
  let arms := fun (b : Bool) => Plan.leading p.before (if b then left else right)
  return (out,.loop p.entry arms (.leaf ⟨tail,.caller p.result⟩))

def Meets (start h k : Frame aliases) (a : Arm) : Prop :=
  start.advance a.code = some (a.dest.select h k)

theorem rounds_sound {arm : Bool → List Schedule → Arm}
    (each : ∀ b ss, Meets h h k (arm b ss)) (choices : Schedule) :
    Meets h h k (rounds arm choices) := by
  cases choices with
  | done => exact Frame.advance_iff.mpr rfl
  | round b children more =>
    have ih := rounds_sound each more
    have typed := each b children
    unfold Meets at typed ih ⊢
    rw [rounds]
    cases d : (arm b children).dest <;> rw [d] at typed <;> simp only [d,prepend]
    · exact cat typed ih
    · simpa [d] using typed
    · simpa [d] using typed

private theorem suffix {a b : List Instr} (first : f.advance a = some start)
    (both : f.advance (a ++ b) = some k) : start.advance b = some k := by
  rw [Frame.advance_iff,eval_append,Frame.advance_iff.mp first] at both
  exact Frame.advance_iff.mpr both

-- 进入一层循环，先由归纳假设处理任意轮数的子路径，再区分跳出和返回。
theorem loop_sound {entry : List Instr} {arms : Bool → Plan} {rest : Plan}
    {inner : Frame aliases} (init : start.advance entry = some inner)
    (each : ∀ b ss, Meets inner inner k (run (arms b) ss))
    (post : ∀ ss, Meets inner h k (run rest ss)) (ss : List Schedule) :
    Meets start h k (run (.loop entry arms rest) ss) := by
  let a := rounds (fun b => run (arms b)) (ss.headD .done)
  have typed : Meets inner inner k a := rounds_sound each _
  unfold Meets at typed ⊢
  rw [run]
  change start.advance (match a.dest with
    | .caller _ => prepend entry a
    | _ => prepend (entry ++ a.code) (run rest (ss.drop 1))).code = _
  cases d : a.dest <;> rw [d] at typed
  · exact cat (cat init typed) (post _)
  · exact cat (cat init typed) (post _)
  · simp only [prepend,show (rounds (fun b => run (arms b)) (ss.headD .done)).dest = _ from d]
    exact cat init typed

-- 每个片段只依赖入口、本层判断点和调用者出口。保留结构，供不同执行模型复用。
inductive Checked (k : Frame aliases) : Frame aliases → Frame aliases → Plan → Prop where
  | leaf {start h a} (ok : Meets start h k a) : Checked k start h (.leaf a)
  | leading {start mid h : Frame aliases} {xs rest} (ok : start.advance xs = some mid)
      (next : Checked k mid h rest) : Checked k start h (.leading xs rest)
  | loop {start inner h : Frame aliases} {entry} {arms : Bool → Plan} {rest} (ok : start.advance entry = some inner)
      (each : ∀ b, Checked k inner inner (arms b)) (post : Checked k inner h rest) :
      Checked k start h (.loop entry arms rest)

theorem Checked.meets {q : Plan} (ok : Checked k start h q) (ss : List Schedule) :
    Meets start h k (run q ss) := by
  induction ok generalizing ss with
  | leaf ok => exact ok
  | leading ok _ ih => exact cat ok (ih ss)
  | loop ok _ _ each post => exact loop_sound ok each post ss

theorem build_checked {tree : Tree} {plan : Plan} (here : f.advance c.atNode = some start)
    (head : f.advance c.atHead = some h) (caller : f.advance c.atCaller = some k)
    (pass : build f c tree = some plan) : Checked k start h plan := by
  induction tree generalizing c start h plan with
  | leaf a =>
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨code,_,next⟩ := Option.bind_eq_some_iff.mp next
    have base : f.advance (a.dest.select c.atHead c.atCaller) = some (a.dest.select h k) := by
      cases a.dest
      · exact head
      · exact head
      · exact caller
    cases valid : agrees f (some (c.atNode ++ code)) (a.dest.select c.atHead c.atCaller) with
    | false => simp [guard,valid,failure] at next
    | true =>
      simp [guard,valid] at next
      subst plan
      exact .leaf (suffix here ((agrees_iff base).mp valid))
  | loop init test arms rest children tail =>
    obtain ⟨inner,entry,next⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨left,a,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨right,b,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨after,post,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    apply Checked.loop (suffix (b := init ++ test) here entry)
    · intro choice
      cases choice
      · exact children false entry entry caller b
      · exact children true entry entry caller a
    · exact tail (c := c.resume init test) entry head caller post

theorem build_sound {tree : Tree} {plan : Plan} (here : f.advance c.atNode = some start)
    (head : f.advance c.atHead = some h) (caller : f.advance c.atCaller = some k)
    (pass : build f c tree = some plan) (ss : List Schedule) :
    Meets start h k (run plan ss) :=
  (build_checked here head caller pass).meets ss

variable {p : Program} {plan : Plan}

private theorem parts (pass : check f p = some (k,plan)) :
    ∃ h tail mid left right, f.advance p.entry = some h ∧
      finish p h.env = some tail ∧ h.advance tail = some k ∧
      h.advance p.before = some mid ∧
      build f (root p tail) (p.arms true) = some left ∧
      build f (root p tail) (p.arms false) = some right ∧
      plan = .loop p.entry (fun b => .leading p.before (if b then left else right))
        (.leaf ⟨tail,.caller p.result⟩) := by
  obtain ⟨h,initial,next⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨tail,built,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,post,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨mid,before,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨left,a,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨right,b,eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  exact ⟨h,tail,mid,left,right,initial,built,post,before,a,b,rfl⟩

theorem exits_to_caller (pass : check f p = some (k,plan)) (s : Schedule) :
    ∃ src, (run plan [s]).dest = .caller src := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := parts pass
  simp only [run]
  generalize rounds _ _ = a
  cases d : a.dest <;> simp [prepend, d]

theorem checked (pass : check f p = some (k,plan)) : Checked k f k plan := by
  obtain ⟨head,tail,mid,left,right,initial,_,post,before,a,b,rfl⟩ := parts pass
  apply Checked.loop initial
  · intro choice
    apply Checked.leading before
    have node : f.advance (root p tail).atNode = some mid := cat initial before
    have hd : f.advance (root p tail).atHead = some head := initial
    have endPoint : f.advance (root p tail).atCaller = some k := cat initial post
    cases choice
    · exact build_checked node hd endPoint b
    · exact build_checked node hd endPoint a
  · exact .leaf post

theorem path_checked (pass : check f p = some (k,plan)) (choices : Schedule) :
    f.advance (run plan [choices]).code = some k := by
  have typed := (checked pass).meets [choices]
  unfold Meets at typed
  cases d : (run plan [choices]).dest <;> rw [d] at typed <;> exact typed

-- 非局部返回逐层穿过循环，永远不走该层的后段。
theorem skips_rest {arms : Bool → Plan} {ss : List Schedule} {src : Name}
    (entry : List Instr) (rest : Plan)
    (jump : (rounds (fun b => run (arms b)) (ss.headD .done)).dest = .caller src) :
    run (.loop entry arms rest) ss =
      prepend entry (rounds (fun b => run (arms b)) (ss.headD .done)) := by
  simp only [run,jump]

theorem resumes_parent {arms : Bool → Plan} {ss : List Schedule}
    (entry : List Instr) (rest : Plan)
    (jump : (rounds (fun b => run (arms b)) (ss.headD .done)).dest = .stop) :
    run (.loop entry arms rest) ss =
      prepend (entry ++ (rounds (fun b => run (arms b)) (ss.headD .done)).code)
        (run rest (ss.drop 1)) := by
  simp only [run,jump]

theorem caller_sound {heap : Heap} {last : Frame aliases} {tail : List Instr}
    (wf : NoFuture heap) (entry : project heap = f.table)
    (pass : check f p = some (k,plan)) (caller : k.advance tail = some last)
    (choices : Schedule) :
    ∃ final, evalWith Heap.step f.env heap ((run plan [choices]).code ++ tail) =
      some (last.env,final) ∧ project final = last.table ∧
      OwnOK last.env (project final) ∧ NoFuture final := by
  have full := Frame.advance_iff.mp (cat (path_checked pass choices) caller)
  rw [← entry] at full
  obtain ⟨owns,final,ran,proj,safe⟩ := sound wf (entry.symm ▸ f.owns) full
  exact ⟨final,ran,proj,proj.symm ▸ owns,safe⟩

theorem prefix_sound {heap : Heap} {choices : Schedule} {part : List Instr}
    (wf : NoFuture heap) (entry : project heap = f.table)
    (pass : check f p = some (k,plan)) (pre : part <+: (run plan [choices]).code) :
    ∃ e final, evalWith Heap.step f.env heap part = some (e,final) ∧
      OwnOK e (project final) ∧ NoFuture final := by
  exact Frame.prefix_sound wf entry (Frame.advance_iff.mp (path_checked pass choices)) pre

theorem only_result {out : Frame []} (pass : check Frame.start p = some (out,plan)) :
    ∃ s, out.env p.ret = some s ∧ (∀ z, z ≠ p.ret → out.env z = none) ∧
      ∀ r, out.table.live r = true ↔ r = s := by
  obtain ⟨_,_,_,_,_,initial,built,post,_⟩ := parts pass
  exact finish_only initial built post

-- 在调用者的出口清理返回值后，所有槽都应为空。直接观察参考堆。
theorem closed {out : Frame []} (pass : check Frame.start p = some (out,plan))
    (choices : Schedule) :
    ∃ heap, Owner.run ((run plan [choices]).code ++ [.free p.ret]) = some (empty,heap) ∧
      NoFuture heap ∧ ∀ s, heap.data s = none := by
  obtain ⟨s,bound,other,_⟩ := only_result pass
  have typed := Frame.advance_iff.mp (path_checked pass choices)
  have wf : NoFuture {} := by intro a r g found; cases found
  obtain ⟨h,ran,proj,safe⟩ := (sound wf empty_ok typed).2
  have owns : OwnOK out.env (project h) := proj.symm ▸ out.owns
  obtain ⟨e,heap,_,done,spec,finalOK,last⟩ := cleanup_spec [p.ret] safe owns
  have noneLeft : e = empty := by
    funext z
    rw [spec.names]
    by_cases eq : z = p.ret <;> simp [eq,empty,other]
  subst e
  refine ⟨heap,?_,last,?_⟩
  · simp [cleanup,bound] at done
    rw [Owner.run,eval_append]
    change evalWith Heap.step empty {} _ = some (out.env,h) at ran
    rw [ran]
    exact done
  · intro r
    simpa [project,empty] using finalOK.cover r

end SHITalgebra.Owner.Nested
