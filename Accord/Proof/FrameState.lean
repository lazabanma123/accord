import Accord.Proof.ReturnSlots

/-! 实际帧的有限扫描范围和腾空记录。入口保存本次过程看到的堆；
    参数与暂存值可以和调用者不同。只讨论没有编译期语法宿主的 L1 执行。 -/
namespace Accord.Run

/-- 空槽不携带隐形的子树。重新开槽时不会意外继承前任的清理责任。 -/
def Attached (heap : SHITalgebra.Heap) (trees : Std.HashMap Nat (Array Stored)) : Prop :=
  ∀ i, heap.data i = none → trees[i]? = none

namespace Attached
variable {heap : SHITalgebra.Heap} {trees : Std.HashMap Nat (Array Stored)}

theorem erase (h : Attached heap trees) (s : Nat) : Attached heap (trees.erase s) := by
  intro i empty
  simp [Std.HashMap.getElem?_erase,h i empty]

theorem insert (h : Attached heap trees) {s : Nat} (live : (heap.data s).isSome)
    (xs : Array Stored) : Attached heap (trees.insert s xs) := by
  intro i empty
  have ne : s ≠ i := by rintro rfl; rw [empty] at live; contradiction
  simp [Std.HashMap.getElem?_insert,ne,h i empty]

end Attached

/-- 每个活名字、物理槽和发生过变化的世代都在扫描范围内。
    相对于这一帧的入口，腾空记录精确刻画同槽释放再创建，不能用载荷相等替代。 -/
structure Tracked (entry f : Frame) : Prop extends Within f, Return.Records entry f where
  runtime : f.exec.syntaxHost = none
  attached : Attached f.heap f.trees

namespace Tracked

variable {a f g : Frame}

theorem start (bound : Within f) (plain : f.exec.syntaxHost = none)
    (fresh : f.released = {}) (trees : Attached f.heap f.trees) : Tracked f f :=
  ⟨bound,Return.Records.start rfl fresh,plain,trees⟩

theorem changeTrees (h : Tracked a f) (trees : Attached f.heap g.trees)
    (env : g.env = f.env) (heap : g.heap = f.heap)
    (width : g.width = f.width) (release : g.released = f.released)
    (host : g.exec.syntaxHost = f.exec.syntaxHost) : Tracked a g := by
  refine ⟨?_,h.toRecords.same (by rw [heap]) release,host.trans h.runtime,by rwa [heap]⟩
  constructor <;> intros <;> simp only [env,heap] <;>
    first | apply h.names | apply h.data | apply h.epochs
  all_goals rwa [← width]

theorem same (h : Tracked a f) (env : g.env = f.env) (heap : g.heap = f.heap)
    (width : g.width = f.width) (release : g.released = f.released)
    (host : g.exec.syntaxHost = f.exec.syntaxHost) (trees : g.trees = f.trees) : Tracked a g :=
  h.changeTrees (by rw [trees]; exact h.attached) env heap width release host

theorem snapshot (h : Tracked a f) : Tracked a (compact f) := by
  rw [compact_eq h.toWithin]
  exact h.same rfl rfl rfl rfl rfl rfl

end Tracked

namespace Physical

theorem bind_ok {α β} {m : Check α} {k : α → Check β} {v}
    (ok : (m >>= k) = .ok v) : ∃ x, m = .ok x ∧ k x = .ok v := by
  cases m with
  | error => contradiction
  | ok x => exact ⟨x,rfl,ok⟩

theorem fold_ok {α β} {xs : List α} {step : α → β → Check (ForInStep β)}
    {u v : β} (P : β → Prop) (init : P u) (ok : forIn xs u step = .ok v)
    (each : ∀ x ∈ xs, ∀ p, P p → ∀ t, step x p = .ok t → P t.value) : P v := by
  induction xs generalizing u with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    exact init
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := bind_ok ok
    have h := each x (by simp) u init t one
    cases t with
    | done q => cases rest; exact h
    | yield q => exact ih h rest (fun y hy => each y (List.mem_cons_of_mem _ hy))

variable {f g : Frame}

theorem live_ok {x s} (ok : liveSlot f x = .ok s) :
    f.env x = some s ∧ (f.heap.data s).isSome := by
  unfold liveSlot at ok
  repeat' first | contradiction | split at ok
  cases ok
  exact ⟨by assumption,by assumption⟩

theorem pop_shape {v} (ok : pop f = .ok (v,g)) : g = {f with stack := g.stack} := by
  unfold pop at ok
  split at ok <;> first | contradiction | cases ok; rfl

theorem popInt_shape {v} (ok : popInt f = .ok (v,g)) : g = {f with stack := g.stack} := by
  unfold popInt at ok
  obtain ⟨⟨s,r⟩,one,rest⟩ := bind_ok ok
  cases s <;> first | contradiction | cases rest; exact pop_shape one

theorem popArgs_shape {vs n} (ok : popArgs f n = .ok (vs,g)) : g = {f with stack := g.stack} := by
  simp only [popArgs,Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  obtain ⟨⟨u,vs⟩,fold,rest⟩ := bind_ok ok
  cases rest
  refine fold_ok (fun z : Frame × List Value => z.1 = {f with stack := z.1.stack}) rfl fold ?_
  intro _ _ p same t hit
  obtain ⟨⟨v,q⟩,pop,eq⟩ := bind_ok hit
  cases eq
  have one := pop_shape pop
  dsimp only [ForInStep.value]
  rw [one,same]

end Physical

/-- finish 只扫描到 width。由实际执行保持的 Within 把这个结论扩展到所有编号。 -/
structure Cleared (f : Frame) : Prop where
  names : ∀ x, f.env x = none
  data : ∀ s, f.heap.data s = none
  trees : f.trees.isEmpty
  tasks : f.pending = []
  inactive : f.vacant = []
  stack : f.stack = []

private theorem sweep {f : Frame} {xs : List Nat}
    (ok : (forIn xs PUnit.unit fun i _ => (do
      if (f.env i).isSome || (f.heap.data i).isSome then throw s!"LEAK: 槽位或名字 {i} 未清理"
      pure (.yield .unit) : Check (ForInStep PUnit))) = .ok .unit) :
    ∀ i ∈ xs, f.env i = none ∧ f.heap.data i = none := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨u,first,rest⟩ := Physical.bind_ok ok
    split at first
    · contradiction
    rename_i clear
    cases first
    simp only [List.forall_mem_cons]
    exact ⟨by simpa using clear,ih rest⟩

theorem finish_cleared {f : Frame} {v} (bound : Within f) (pass : finish f = .ok v) :
    Cleared f := by
  by_cases ret : (f.exit == some Exit.returned) = true
  case neg => simp only [finish,ret] at pass; contradiction
  cases result : f.result
  case none => simp only [finish,ret,result,↓reduceIte] at pass; contradiction
  by_cases trees : f.trees.isEmpty = true
  case neg => simp only [finish,ret,result,trees,↓reduceIte] at pass; contradiction
  by_cases tasks : f.pending.isEmpty = true
  case neg => simp only [finish,ret,result,trees,tasks,↓reduceIte] at pass; contradiction
  by_cases inactive : f.vacant.isEmpty = true
  case neg => simp only [finish,ret,result,trees,tasks,inactive,↓reduceIte] at pass; contradiction
  by_cases stack : f.stack.isEmpty = true
  case neg => simp only [finish,ret,result,trees,tasks,inactive,stack,↓reduceIte] at pass; contradiction
  simp only [finish,ret,result,trees,tasks,inactive,stack,↓reduceIte,Std.Legacy.Range.forIn_eq_forIn_range'] at pass
  obtain ⟨⟨⟩,scan,_⟩ := Physical.bind_ok pass
  have below := sweep (f := f) scan
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,
    ← List.range_eq_range',List.mem_range] at below
  exact ⟨fun i => if h : i < f.width then (below i h).1 else bound.names i (Nat.le_of_not_gt h),
    fun i => if h : i < f.width then (below i h).2 else bound.data i (Nat.le_of_not_gt h),
    trees,by simpa using tasks,by simpa using inactive,by simpa using stack⟩

-- 不能只引用 finish 自身。人为把对象藏在扫描范围之外，finish 仍然成功。
private def hidden : Frame :=
  {exec := ⟨none,1,none,none,none⟩, result := some (.scalar 0), exit := some .returned,
   env := SHITalgebra.put SHITalgebra.Owner.empty 1 (some 2)
   heap.data := SHITalgebra.put (fun _ => none) 2 (some 42)}

example : finish hidden = .ok (.scalar 0) ∧ ¬ Within hidden ∧ ¬ Cleared hidden := by
  refine ⟨?_,fun h => ?_,fun h => ?_⟩
  · simp [finish,hidden]; rfl
  · have : some 42 = (none : Option Nat) := h.data 2 (by decide)
    contradiction
  · have : some 2 = (none : Option Nat) := h.names 1
    contradiction

end Accord.Run
