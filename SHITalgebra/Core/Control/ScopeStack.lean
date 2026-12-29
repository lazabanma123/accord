import SHITalgebra.Core.Control.Lexical

/-! 结构化控制流已标出作用域的进入和正常退出。栈顶在左，栈中仅存名字。
每条路径返回一个整槽。两臂共享入口，分别生成清理，最终须交出同一结果槽。 -/
namespace SHITalgebra.Owner.ScopeStack
open Structured (E Code)

abbrev Stack := List (List Name)

inductive Path where
  | enter (body : List Instr) (inner : Path)
  | leave (rest : Path)
  | branch (yes no : Path)
  | give (src : Name)

def push (st : Stack) (body : List Instr) : Stack := bindings body :: st

theorem active (levels : Lexical.Levels) (st : Stack) :
    (levels.foldl push st).flatten = Lexical.collect st.flatten levels := by
  induction levels generalizing st with
  | nil => rfl
  | cons body inner ih => exact ih (push st body)

-- 这里只处理不持有外部别名的函数。每个活的所有者都归某一层负责。
def Covers (f : Frame []) (st : Stack) : Prop :=
  ∀ z t, f.env z = some t → z ∈ st.flatten

-- 从表里去掉本函数负责的名字，余下的绑定必须恰好等于调用者保留的部分。
def Partition (keep : Env) (f : Frame []) (st : Stack) : Prop :=
  ∀ z, (if z ∈ st.flatten then none else f.env z) = keep z

def Only (out : Frame []) (ret : Name) (keep : Env := empty) : Prop :=
  (∃ s, out.env ret = some s) ∧ ∀ z, z ≠ ret → out.env z = keep z

-- 栈只追踪绑定的增删与交接。读写许可由调用边界另行检查。
def FixedBindings (keep : Env) (code : Code) : Prop :=
  ∀ {ops d}, Structured.Observe code ops d →
    ∀ i ∈ ops, ∀ z ∈ touched i, keep z = none

variable {f m out : Frame []} {st : Stack} {xs : List Name} {ret src : Name}
  {body tail : List Instr} {path : Path} {code : Code} {keep : Env}

theorem Partition.enter (part : Partition keep f st) (pass : f.advance body = some m)
    (vis : ∀ i ∈ body, ∀ z ∈ touched i, keep z = none) :
    Partition keep m (push st body) := by
  obtain ⟨_,lo⟩ := Target.lower_of_advance pass
  intro z
  by_cases added : z ∈ bindings body
  · obtain ⟨i,mem,eq⟩ := List.mem_filterMap.mp added
    have clear := vis i mem z (by cases i <;> simp [touched] at eq ⊢ <;> grind)
    simp [push,added,clear]
  simp only [push,List.flatten_cons,List.mem_append,added,false_or]
  by_cases old : z ∈ st.flatten
  · simpa [old] using part z
  have prior : f.env z = keep z := by simpa [old] using part z
  rw [ite_eq_right old]
  cases bound : keep z with
  | none =>
    cases live : m.env z with
    | none => rfl
    | some s =>
      have e := (binding_origin lo live).resolve_left added
      simp [prior,bound] at e
  | some s =>
    have absent : z ∉ body.flatMap touched := by
      intro hz
      obtain ⟨i,mem,touch⟩ := List.mem_flatMap.mp hz
      have clear := vis i mem z touch
      simp [bound] at clear
    exact ((frame_effect (Frame.advance_iff.mp pass)).1 z absent).trans (prior.trans bound)

theorem Partition.leave (part : Partition keep f (xs :: st))
    (pass : f.advance (cleanup f.env xs) = some m) : Partition keep m st := by
  obtain ⟨_,lo⟩ := Target.lower_of_advance pass
  intro z
  rw [Target.cleanup_names lo,← part z]
  by_cases a : z ∈ xs <;> by_cases b : z ∈ st.flatten <;> simp [a,b]

theorem pushed (cover : Covers f st) (pass : f.advance body = some m) :
    Covers m (push st body) := by
  obtain ⟨_,lo⟩ := Target.lower_of_advance pass
  intro z t found
  exact List.mem_append.mpr ((binding_origin lo found).imp_right (cover z t))

theorem popped (cover : Covers f (xs :: st))
    (pass : f.advance (cleanup f.env xs) = some m) : Covers m st := by
  obtain ⟨_,lo⟩ := Target.lower_of_advance pass
  intro z t found
  rw [Target.cleanup_names lo] at found
  split at found
  · contradiction
  · exact (List.mem_append.mp (cover z t found)).resolve_left (by assumption)

-- 弹栈保留实际堆的更新。被释放槽的世代增加一次，其余槽与退出前保持一致。
theorem pop_exit {h : Heap} (wf : NoFuture h) (entry : project h = f.table)
    (pass : f.advance (cleanup f.env xs) = some m) :
    ∃ k, evalWith Heap.step f.env h (cleanup f.env xs) = some (m.env,k) ∧
      project k = m.table ∧ NoFuture k ∧ Exit xs f.env h m.env k := by
  obtain ⟨e,k,typed,ran,spec,_,safe⟩ := cleanup_spec xs wf (entry.symm ▸ f.owns)
  rw [entry,Frame.advance_iff.mp pass] at typed
  obtain ⟨names,table⟩ := Prod.mk.inj (Option.some.inj typed)
  subst e
  exact ⟨k,ran,table.symm,safe,spec⟩

private theorem result (part : Partition keep f st)
    (vis : FixedBindings keep (.block tail .caller))
    (gen : Target.unwind f.env st.flatten (some (src,ret)) = some tail)
    (pass : f.advance tail = some out) : Only out ret keep := by
  obtain ⟨_,lo⟩ := Target.lower_of_advance pass
  rw [Target.unwind] at gen
  split at gen
  · contradiction
  rename_i outside
  cases gen
  cases bound : f.env src with
  | none => simp [lower,resolve,bound] at lo
  | some s =>
    cases fresh : f.env ret with
    | some _ => simp [lower,resolve,bound,fresh] at lo
    | none =>
      simp [lower,resolve,bound,fresh] at lo
      obtain ⟨⟨_,_⟩,clean,eq⟩ := Option.bind_eq_some_iff.mp lo
      cases eq
      obtain ⟨_,_,old,new,other⟩ := move_spec f.owns bound fresh
      have names : ∀ z, out.env z =
          if z ∈ st.flatten then none else transfer f.env src ret z := Target.cleanup_names clean
      refine ⟨⟨s,by rw [names,ite_eq_right outside,new]⟩,?_⟩
      intro z ne
      rw [names]
      by_cases eq : z = src
      · subst z
        have clear := vis .done (.move src ret) (by simp) src (by simp [touched])
        simp [old,clear]
      · rw [other z eq ne]
        exact part z

private theorem same {a b : Frame []} (left : Only a ret keep) (right : Only b ret keep)
    (eq : a.env ret = b.env ret) : a = b := by
  apply Frame.same_frame _ (by simp)
  funext z
  by_cases h : z = ret
  · exact h.symm ▸ eq
  · rw [left.2 z h,right.2 z h]

-- leave 是降级后的作用域边界。不能指定要释放的名字，也不能从空栈退出。
def compile (ret : Name) (f : Frame []) (st : Stack) : Path → Option (Frame [] × Code)
  | .enter body inner => do
    guard (Scoped.allowed body)
    let mid ← f.advance body
    let (last,k) ← compile ret mid (push st body) inner
    return (last,.seq (.block body .next) k)
  | .leave rest => do
    let xs :: outer := st | none
    let cleanupCode := cleanup f.env xs
    let mid ← f.advance cleanupCode
    let (last,k) ← compile ret mid outer rest
    return (last,.seq (.block cleanupCode .next) k)
  | .branch yes no => do
    let (a,l) ← compile ret f st yes
    let (b,r) ← compile ret f st no
    guard (a.env ret == b.env ret)
    return (a,.branch l r)
  | .give src => do
    let final ← Target.unwind f.env st.flatten (some (src,ret))
    let last ← f.advance final
    return (last,.block final .caller)

theorem checked_with (part : Partition keep f st) (vis : FixedBindings keep code)
    (ok : compile ret f st path = some (out,code)) :
    Only out ret keep ∧ ∀ g, E f code g out := by
  induction path generalizing f st code out with
  | enter body inner ih =>
    rw [compile] at ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨mid,pass,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨last,k⟩,nested,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have head := part.enter pass (vis (.pause (.cut (List.prefix_refl body))))
    obtain ⟨only,typed⟩ := ih head
      (fun obs i mem => vis (.pass .done obs) i (List.mem_append_right _ mem)) nested
    exact ⟨only,fun g => .seq (.next pass) (typed g)⟩
  | leave rest ih =>
    cases st with
    | nil => simp [compile] at ok
    | cons xs outer =>
      rw [compile] at ok
      obtain ⟨mid,pass,later⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨last,k⟩,nested,eq⟩ := Option.bind_eq_some_iff.mp later
      cases eq
      obtain ⟨only,typed⟩ := ih (part.leave pass)
        (fun obs i mem => vis (.pass .done obs) i (List.mem_append_right _ mem)) nested
      exact ⟨only,fun g => .seq (.next pass) (typed g)⟩
  | branch yes no left right =>
    rw [compile] at ok
    obtain ⟨⟨a,l⟩,yesOK,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨b,r⟩,noOK,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,agree,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨oa,ta⟩ := left part (fun obs => vis (.yes obs)) yesOK
    obtain ⟨ob,tb⟩ := right part (fun obs => vis (.no obs)) noOK
    have equal := same oa ob (by simpa [guard] using agree)
    subst b
    exact ⟨oa,fun g => .branch (ta g) (tb g)⟩
  | give src =>
    rw [compile] at ok
    obtain ⟨tail,gen,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨last,pass,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨result part vis gen pass,fun _ => .caller pass⟩

theorem checked (cover : Covers f st) (ok : compile ret f st path = some (out,code)) :
    Only out ret ∧ ∀ g, E f code g out := by
  apply checked_with _ (by simp [FixedBindings,empty]) ok
  intro z
  cases live : f.env z with
  | none => simp [empty]
  | some s => simp [cover z s live,empty]

-- 返回路径没有可接后段的出口。否则同一条轨迹必须同时交出空表和结果表。
theorem Only.no_next (only : Only out ret keep) (typed : ∀ g, E f code g out)
    (ops : List Instr) : ¬ Structured.Observe code ops (some .next) := by
  intro seen
  obtain ⟨s,bound⟩ := only.1
  have a : f.advance ops = some Frame.start := Structured.checked (typed Frame.start) seen
  have b : f.advance ops = some out := Structured.checked (typed out) seen
  have eq := Option.some.inj (b.symm.trans a)
  rw [eq] at bound
  contradiction

theorem no_next (cover : Covers f st) (ok : compile ret f st path = some (out,code))
    (ops : List Instr) : ¬ Structured.Observe code ops (some .next) :=
  (checked cover ok).1.no_next (checked cover ok).2 ops

-- 从空入口出发，任意观察前缀都能执行。若抵达返回点，恰好剩下一个活槽。
theorem sound {xs : List Instr} {d : Option Structured.Port}
    (ok : compile ret Frame.start [] path = some (out,code))
    (seen : Structured.Observe code xs d) :
    ∃ e k, Owner.run xs = some (e,k) ∧ OwnOK e (project k) ∧ NoFuture k ∧
      (d = some .caller → ∃ s, e ret = some s ∧ ∀ t, (k.data t).isSome = true ↔ t = s) := by
  obtain ⟨⟨⟨s,bound⟩,only⟩,typed⟩ := checked (by simp [Covers,Frame.start,empty]) ok
  have wf : NoFuture {} := by intro a r n h; cases h
  obtain ⟨e,k,ran,owns,safe,_,done⟩ := Structured.sound (typed Frame.start) wf rfl seen
  refine ⟨e,k,ran,owns,safe,?_⟩
  intro endPoint
  obtain ⟨names,table⟩ := done endPoint
  refine ⟨s,names.symm ▸ bound,fun t => ?_⟩
  change (project k).live t = true ↔ _
  rw [table,out.owns.cover]
  constructor
  · rintro ⟨z,live⟩
    by_cases eq : z = ret
    · subst z
      exact Option.some.inj (live.symm.trans bound)
    · rw [only z eq] at live
      contradiction
  · rintro rfl
    exact ⟨ret,bound⟩

end SHITalgebra.Owner.ScopeStack
