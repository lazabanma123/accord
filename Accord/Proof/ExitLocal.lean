import Accord.Proof.ReturnRoot
import Accord.Proof.ReturnStatus

/-! 独立帧从空堆开始，不向外归还任何资源。沿执行路径从名字、活槽
    逐层推出树表和等待表也已经清空，包括在嵌套调用中启动的任务。 -/
namespace Accord.Run.Entry
open NameBalance ExitPorts Physical

variable {code : CheckedProcedures} {n d : Nat} {p : Procedure} {f g : Frame}
    {args : List Input.Arg} {output : Option Nat} {layout : Option ReturnCheck.Fields}

structure EmptyStore (f : Frame) : Prop where
  names : ∀ x, f.env x = none
  data : ∀ s, f.heap.data s = none
  trees : f.trees.isEmpty
  tasks : f.pending = []
  inactive : f.vacant = []

theorem empty_store (proof : Access.Verified code n d p f)
    (ran : executeCode code.items d p.code f = .ok g)
    (heap : ∀ s, f.heap.data s = none) (idle : f.pending = [])
    (zero : ∀ i, count g i = 0) : EmptyStore g := by
  obtain ⟨tracked,hidden,jobs,_⟩ := coverage proof ran
  have noneAt : ∀ i, g.env i = none := fun i => (count_zero (zero i)).1
  have cleared : ∀ s, g.heap.data s = none := by
    intro s
    apply Classical.byContradiction
    intro live
    have old := (hidden (s := s) ⟨Option.isSome_iff_ne_none.mpr live,by simp [noneAt]⟩).1
    rw [heap] at old
    contradiction
  refine ⟨noneAt,cleared,?_,?_,?_⟩
  · apply Std.HashMap.isEmpty_iff_forall_not_mem.mpr
    intro i mem
    have found := Std.HashMap.mem_iff_isSome_getElem?.mp mem
    rw [tracked.attached i (cleared i)] at found
    contradiction
  · have final := jobs (by simp [Tasks,idle])
    cases eq : g.pending with
    | nil => rfl
    | cons x xs =>
      obtain ⟨k,dep⟩ := x
      have live := final (k := k) (dep := dep) (by rw [eq]; simp) (Or.inl rfl)
      rw [cleared] at live
      contradiction
  exact List.eq_nil_iff_forall_not_mem.mpr (fun i => (count_zero (zero i)).2)

private theorem scalar_args (plain : args.any (·.1.heap) = false) (k : Nat) :
    parameters returned k (args.map Prod.fst) = [] := by
  induction args generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons,Bool.or_eq_false_iff] at plain
    have no : returned x.1 = false := by
      obtain ⟨m,x⟩ := x
      cases m <;> first | rfl | cases plain.1
    simp [parameters,no,ih plain.2]

theorem isolated {a child : Frame} {label : String}
    (entry : enter f args (Cross p args layout) = .ok (a,child))
    (proof : Access.Verified code n d p (stamp child label))
    (ran : executeCode code.items d p.code (stamp child label) = .ok g)
    (matching : ResultPorts.compatible g.bundle layout)
    (done : Exact args p.output (Cross p args layout) g)
    (localOnly : Cross p args layout = false) : EmptyStore g := by
  have mix := (enter_mixed entry).2
  refine empty_store proof ran ?_ ?_ ?_
  · intro s
    simp only [stamp,mix.heap,localOnly,Bool.false_eq_true,↓reduceIte]
  · simp [stamp,mix.pending,localOnly]
  intro i
  have shape := localOnly
  simp only [Cross,Bool.or_eq_false_iff,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at shape
  obtain ⟨⟨rfl,out⟩,plain⟩ := shape
  have bundle : g.bundle = none := by
    cases hb : g.bundle
    · rfl
    rw [hb] at matching; contradiction
  rw [done.counts,localOnly]
  simp [claims,scalar_args plain,out,bundle,ExitPorts.root,ResultPorts.owners]

private theorem sweep (h : EmptyStore f) (xs : List Nat) :
    (forIn xs PUnit.unit fun i _ => (do
      if (f.env i).isSome || (f.heap.data i).isSome then throw s!"LEAK: 槽位或名字 {i} 未清理"
      pure (.yield .unit) : Check (ForInStep PUnit))) = .ok .unit := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons]
    simp only [h.names,h.data,Option.isSome_none,Bool.false_or,Bool.false_eq_true,↓reduceIte,
      pure_bind] at ih ⊢
    exact ih

theorem finish_empty (h : EmptyStore f) {v} (ret : f.exit = some .returned)
    (value : f.result = some v) (stack : f.stack = []) : finish f = .ok v := by
  simp only [finish,ret,value,h.trees,h.tasks,h.inactive,stack,
    List.isEmpty_nil,↓reduceIte,Std.Legacy.Range.forIn_eq_forIn_range']
  rw [sweep h]
  rfl

/-- 独立帧的 finish 剩余错误都在返回控制和值栈上。 -/
inductive ControlFault (f : Frame) : String → Prop
  | falling (no : f.exit ≠ some .returned) : ControlFault f "内部错误：函数未到达返回出口"
  | result (no : f.result = none) : ControlFault f "内部错误：函数没有返回值"
  | stack (extra : f.stack ≠ []) : ControlFault f "内部错误：值栈非空"

theorem finish_fault (h : EmptyStore f) {err} (bad : finish f = .error err) :
    ControlFault f err := by
  by_cases exits : (f.exit == some Exit.returned) = true
  case neg =>
    simp only [finish,exits] at bad
    cases bad
    exact .falling (fun e => exits (by rw [e]; rfl))
  cases value : f.result with
  | none =>
    simp only [finish,exits,value,↓reduceIte] at bad
    cases bad
    exact .result value
  | some v =>
    by_cases stack : f.stack = []
    · have ret : f.exit = some .returned := by
        cases e : f.exit with
        | none => rw [e] at exits; contradiction
        | some x => rw [e] at exits; cases x <;> first | rfl | contradiction
      rw [finish_empty h ret value stack] at bad
      contradiction
    have extra : f.stack.isEmpty = false := by simp [stack]
    simp only [finish,exits,value,h.trees,h.tasks,h.inactive,extra,List.isEmpty_nil,
      Bool.false_eq_true,↓reduceIte] at bad
    cases bad
    exact .stack stack

end Accord.Run.Entry
