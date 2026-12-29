import SHITalgebra.Core.Control.Jump
import SHITalgebra.Core.Control.Return

/-! 单个函数中的二臂循环。跳转携带可选的整槽结果，按目标选择退出范围。
判断点和循环出口沿用严格回边约定。调用者有自己的出口契约。 -/
namespace SHITalgebra.Owner.Target

inductive Dest where
  | again
  | stop
  | caller (src : Name)
  deriving Repr

structure Arm where
  code : List Instr
  dest : Dest

structure Shape (α : Type) where
  init : List Instr
  test : List Instr
  before : List Instr
  arms : Bool → α
  after : List Instr
  result : Name
  ret : Name

abbrev Program := Shape Arm

-- locals 由目标和词法嵌套决定，按从内到外的顺序排列。
def unwind (env : Env) (locals : List Name) : Option (Name × Name) → Option (List Instr)
  | none => some (cleanup env locals)
  | some (src,dst) =>
    if dst ∈ locals then none
    else some (.move src dst :: cleanup (transfer env src dst) locals)

variable {env : Env} {locals : List Name} {src ret : Name} {s : Slot}

theorem handoff (env : Env) (locals : List Name) (src ret : Name) :
    (unwind env locals (some (src,ret))).bind (lower env) =
      Return.stage env src ret locals := by
  by_cases inside : ret ∈ locals <;> simp [unwind,Return.stage,inside]

theorem kept_result {h : Heap} (wf : NoFuture h) (ok : OwnOK env (project h))
    (bound : env src = some s) (fresh : env ret = none) (outside : ret ∉ locals) :
    ∃ code e k, unwind env locals (some (src,ret)) = some code ∧
      evalWith Heap.step env h code = some (e,k) ∧ e ret = some s ∧ e src = none ∧
      k.data s = h.data s ∧ k.epoch s = h.epoch s ∧
      Exit locals (transfer env src ret) h e k ∧ OwnOK e (project k) ∧ NoFuture k := by
  obtain ⟨e,ops,k,stage,_,ran,rest⟩ := Return.stage_sound wf ok bound fresh outside
  rw [← handoff] at stage
  obtain ⟨code,gen,lo⟩ := Option.bind_eq_some_iff.mp stage
  exact ⟨code,e,k,gen,by simp [evalWith,lo,ran],rest⟩

def Shape.entry (p : Shape α) := p.init ++ p.test

-- 跳出循环只清理当前臂和本轮的局部名。返回还要清理函数局部名。
def leaveTo (test : List Instr) (outer : List Name) (ret : Name)
    (base : Env) (code : List Instr) (localNames : List Name)
    (dest : Dest) : Option (List Instr) := do
  let (mid,_) ← lower base code
  let (names,payload) := match dest with
    | .caller x => (localNames ++ outer, some (x,ret))
    | .again | .stop => (localNames, none)
  let final ← unwind mid names payload
  return code ++ final ++ (match dest with | .again => test | _ => [])

def leave (p : Shape α) := leaveTo p.test (bindings p.entry) p.ret

def edge (p : Program) (base : Env) (b : Bool) : Option (List Instr) :=
  let arm := p.arms b
  leave p base (p.before ++ arm.code) (bindings arm.code ++ bindings p.before) arm.dest

def finish (p : Shape α) (base : Env) : Option (List Instr) :=
  leave p base p.after (bindings p.after) (.caller p.result)

-- [] 表示条件为假。遇到 break 或 return 后，剩余选择不再可达。
def trace (p : Program) (base : Env) : List Bool → Option (List Instr)
  | [] => finish p base
  | b :: bs => do
    let step ← edge p base b
    match (p.arms b).dest with
    | .again => return step ++ (← trace p base bs)
    | .stop => return step ++ (← finish p base)
    | .caller _ => return step

variable {p : Program} {b : Bool}

theorem skips_after (jump : (p.arms b).dest = .caller src) (bs : List Bool) :
    trace p env (b :: bs) = edge p env b := by
  simp [trace,jump]

theorem reaches_after (jump : (p.arms b).dest = .stop) (bs : List Bool) :
    trace p env (b :: bs) = (do
      let step ← edge p env b
      let tail ← finish p env
      return step ++ tail) := by
  simp [trace,jump]

variable {aliases : List Alias} {f head out : Frame aliases} {tail : List Instr}

-- 两条路径从相同的判断点出发。只有目标为调用者才与函数后段的出口比较。
def agrees (h : Frame aliases) (step : Option (List Instr)) (anchor : List Instr) : Bool :=
  (h.join? fun c => if c then step else some anchor).isSome

theorem agrees_iff {step : Option (List Instr)}
    (base : head.advance tail = some out) :
    agrees head step tail = true ↔ step.bind head.advance = some out := by
  rw [agrees,Option.isSome_iff_exists]
  constructor
  · rintro ⟨g,joined⟩
    have same : head.advance tail = some g := Frame.advance_iff.mpr (Frame.join_iff.mp joined false)
    have eq := Option.some.inj (same.symm.trans base)
    subst g
    obtain ⟨xs,gen,typed⟩ := Option.bind_eq_some_iff.mp (Frame.join_iff.mp joined true)
    exact Option.bind_eq_some_iff.mpr ⟨xs,gen,Frame.advance_iff.mpr typed⟩
  · intro pass
    obtain ⟨xs,gen,typed⟩ := Option.bind_eq_some_iff.mp pass
    refine ⟨out,Frame.join_iff.mpr ?_⟩
    intro c
    cases c
    · exact Frame.advance_iff.mp base
    · exact Option.bind_eq_some_iff.mpr ⟨xs,gen,Frame.advance_iff.mp typed⟩

def Dest.select {α : Type} (d : Dest) (loopTarget callerTarget : α) : α :=
  match d with
  | .again | .stop => loopTarget
  | .caller _ => callerTarget

def check (f : Frame aliases) (p : Program) : Option (Frame aliases) := do
  let h ← f.advance p.entry
  let tail ← finish p h.env
  let out ← h.advance tail
  let valid := fun b => agrees h (edge p h.env b) ((p.arms b).dest.select [] tail)
  if valid true && valid false then some out else none

def Balanced (p : Program) (h out : Frame aliases) : Prop :=
  ∀ b, (edge p h.env b).bind h.advance = some ((p.arms b).dest.select h out)

theorem check_iff : check f p = some out ↔
    ∃ h xs, f.advance p.entry = some h ∧ finish p h.env = some xs ∧
      h.advance xs = some out ∧ Balanced p h out := by
  have valid {h g : Frame aliases} {xs : List Instr} (base : h.advance xs = some g) (c : Bool) :
      agrees h (edge p h.env c) ((p.arms c).dest.select [] xs) = true ↔
      (edge p h.env c).bind h.advance = some ((p.arms c).dest.select h g) := by
    have idle : h.advance [] = some h := Frame.advance_iff.mpr rfl
    cases (p.arms c).dest
    · exact agrees_iff idle
    · exact agrees_iff idle
    · exact agrees_iff base
  constructor
  · intro pass
    obtain ⟨h,a,next⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨xs,built,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨g,base,eq⟩ := Option.bind_eq_some_iff.mp next
    dsimp only at eq
    split at eq
    · rename_i both
      cases eq
      refine ⟨h,xs,a,built,base,fun c => (valid base c).mp ?_⟩
      cases c
      · exact (Bool.and_eq_true_iff.mp both).2
      · exact (Bool.and_eq_true_iff.mp both).1
    · contradiction
  · rintro ⟨h,xs,a,built,base,balanced⟩
    simp [check,a,built,base,(valid base true).mpr (balanced true),
      (valid base false).mpr (balanced false)]

theorem cat {a b : List Instr} (first : f.advance a = some head)
    (last : head.advance b = some out) : f.advance (a ++ b) = some out := by
  rw [Frame.advance_iff,eval_append,Frame.advance_iff.mp first]
  exact Frame.advance_iff.mp last

-- 先单独检查目标契约，再按任意有限次选臂组合。返回臂不接公共后缀。
theorem trace_checked (balanced : Balanced p head out)
    (built : finish p head.env = some tail) (post : head.advance tail = some out)
    (choices : List Bool) :
    ∃ code, trace p head.env choices = some code ∧ head.advance code = some out := by
  induction choices with
  | nil => exact ⟨tail,built,post⟩
  | cons c cs ih =>
    obtain ⟨step,gen,typed⟩ := Option.bind_eq_some_iff.mp (balanced c)
    cases jump : (p.arms c).dest <;> rw [jump] at typed
    · obtain ⟨rest,run,done⟩ := ih
      exact ⟨step ++ rest,by simp [trace,gen,jump,run],cat typed done⟩
    · exact ⟨step ++ tail,by simp [trace,gen,jump,built],cat typed post⟩
    · exact ⟨step,(skips_after jump cs).trans gen,typed⟩

def path (f : Frame aliases) (p : Program) (choices : List Bool) : Option (List Instr) := do
  let h ← f.advance p.entry
  let body ← trace p h.env choices
  return p.entry ++ body

theorem path_checked (pass : check f p = some out) (choices : List Bool) :
    ∃ code, path f p choices = some code ∧ f.advance code = some out := by
  obtain ⟨_,_,initial,built,post,balanced⟩ := check_iff.mp pass
  obtain ⟨body,run,typed⟩ := trace_checked balanced built post choices
  exact ⟨_,by simp [path,initial,run],cat initial typed⟩

-- 调用者的代码只需按调用者出口检查一次。
theorem caller_sound {h : Heap} {last : Frame aliases}
    (wf : NoFuture h) (entry : project h = f.table)
    (pass : check f p = some out) (caller : out.advance tail = some last)
    (choices : List Bool) :
    ∃ code k, path f p choices = some code ∧
      evalWith Heap.step f.env h (code ++ tail) = some (last.env,k) ∧
      project k = last.table ∧ OwnOK last.env (project k) ∧ NoFuture k := by
  obtain ⟨code,built,typed⟩ := path_checked pass choices
  have full := Frame.advance_iff.mp (cat typed caller)
  rw [← entry] at full
  obtain ⟨owns,k,ran,proj,safe⟩ := sound wf (entry.symm ▸ f.owns) full
  exact ⟨code,k,built,ran,proj,proj.symm ▸ owns,safe⟩

theorem prefix_sound {h : Heap} {choices : List Bool} {code part : List Instr}
    (wf : NoFuture h) (entry : project h = f.table)
    (pass : check f p = some out) (built : path f p choices = some code) (pre : part <+: code) :
    ∃ e k, evalWith Heap.step f.env h part = some (e,k) ∧ OwnOK e (project k) ∧ NoFuture k := by
  obtain ⟨xs,gen,typed⟩ := path_checked pass choices
  cases Option.some.inj (gen.symm.trans built)
  exact Frame.prefix_sound wf entry (Frame.advance_iff.mp typed) pre

theorem cleanup_names {next : Env} {ops : List Op}
    (lo : lower env (cleanup env locals) = some (next,ops)) (z : Name) :
    next z = if z ∈ locals then none else env z := by
  induction locals generalizing env ops with
  | nil => cases lo; simp
  | cons x xs ih =>
    cases bound : env x with
    | none =>
      rw [cleanup,bound] at lo
      rw [ih lo]
      by_cases eq : z = x <;> simp [eq,bound]
    | some s =>
      simp [cleanup,bound,lower,resolve] at lo
      obtain ⟨⟨e,tail⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp lo
      cases eq
      rw [ih rest]
      by_cases same : z = x <;> simp [same,put]

theorem lower_of_advance {xs : List Instr} (pass : f.advance xs = some out) :
    ∃ ops, lower f.env xs = some (out.env,ops) := by
  obtain ⟨⟨e,ops⟩,lo,more⟩ := Option.bind_eq_some_iff.mp (Frame.advance_iff.mp pass)
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact ⟨ops,lo⟩

-- 条件为假的路径决定调用者契约。由空入口开始，出口只能留下一个结果。
theorem finish_only {p : Shape α} {g h : Frame []} {xs : List Instr}
    (initial : Frame.start.advance p.entry = some h)
    (built : finish p h.env = some xs) (post : h.advance xs = some g) :
    ∃ s, g.env p.ret = some s ∧ (∀ z, z ≠ p.ret → g.env z = none) ∧
      ∀ r, g.table.live r = true ↔ r = s := by
  obtain ⟨_,lo⟩ := lower_of_advance initial
  obtain ⟨_,last⟩ := lower_of_advance post
  obtain ⟨⟨mid,ops⟩,after,rest⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨final,gen,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  simp [lower_append,after] at last
  obtain ⟨⟨e,js⟩,leaveOK,eq⟩ := Option.bind_eq_some_iff.mp last
  cases eq
  change unwind mid (bindings p.after ++ bindings p.entry) (some (p.result,p.ret)) = _ at gen
  rw [unwind] at gen
  split at gen
  · contradiction
  rename_i outside
  cases gen
  cases bound : mid p.result with
  | none => simp [lower,resolve,bound] at leaveOK
  | some s =>
    cases fresh : mid p.ret with
    | some _ => simp [lower,resolve,bound,fresh] at leaveOK
    | none =>
      simp [lower,resolve,bound,fresh] at leaveOK
      obtain ⟨⟨_,_⟩,clean,done⟩ := Option.bind_eq_some_iff.mp leaveOK
      cases done
      have names := cleanup_names (next := g.env) clean
      have ne : p.ret ≠ p.result := by intro bad; rw [bad,bound] at fresh; contradiction
      have keep : g.env p.ret = some s := by
        rw [names,ite_eq_right outside]
        simp [transfer,swap,ne,bound]
      have others (z : Name) (diff : z ≠ p.ret) : g.env z = none := by
        rw [names]
        split
        · rfl
        rename_i absent
        by_cases same : z = p.result
        · simp [transfer,swap,same,fresh]
        simp only [transfer,swap,ite_eq_right same,ite_eq_right diff]
        cases cur : mid z with
        | none => rfl
        | some r =>
          rcases binding_origin after cur with localName | orig
          · exact (absent (List.mem_append_left _ localName)).elim
          rcases binding_origin lo orig with first | entry
          · exact (absent (List.mem_append_right _ first)).elim
          · cases entry
      refine ⟨s,keep,others,fun r => ?_⟩
      rw [g.owns.cover]
      constructor
      · rintro ⟨z,hz⟩
        by_cases same : z = p.ret
        · subst z; exact Option.some.inj (hz.symm.trans keep)
        rw [others z same] at hz
        contradiction
      · rintro rfl; exact ⟨_,keep⟩

theorem only_result {g : Frame []} (pass : check Frame.start p = some g) :
    ∃ s, g.env p.ret = some s ∧ (∀ z, z ≠ p.ret → g.env z = none) ∧
      ∀ r, g.table.live r = true ↔ r = s := by
  obtain ⟨_,_,initial,built,post,_⟩ := check_iff.mp pass
  exact finish_only initial built post

end SHITalgebra.Owner.Target
