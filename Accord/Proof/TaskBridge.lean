import Accord.Interpreter.Memory
import Accord.IR.Loans

/-! 任务借读的静态边与实际等待义务。只讨论顺序模拟的资源约束。 -/
namespace Accord
open SHITalgebra.TaskLoans

theorem Boundary.authorize_iff (ps : Array Procedure) (grants : List String) :
    Boundary.authorize ps grants = .ok () ↔
      ∀ c ∈ (Boundary.summarize ps).capabilities, c ∈ grants := by
  unfold Boundary.authorize
  generalize (Boundary.summarize ps).capabilities = caps
  simp
  split
  · rename_i missing
    obtain ⟨x,mem,no⟩ := missing
    exact iff_of_false (by intro bad; contradiction) (fun all => no (all x mem))
  · rename_i all
    exact iff_of_true rfl (fun x mem => by
      by_cases h : x ∈ grants
      · exact h
      · exact (all ⟨x,mem,h⟩).elim)

namespace Loans
variable {ctx : Scan} {s next : Frame} {x h k : Nat} {label : String}

theorem can_write : writable s x label = .ok () ↔
    ∀ h, (h,Source.localSlot x) ∉ s.links := by
  unfold writable
  split
  · rename_i busy
    obtain ⟨i,hit⟩ := busy_iff.mp busy
    exact iff_of_false (by intro bad; contradiction) (fun none => none i hit)
  · rename_i no
    exact iff_of_true rfl (fun i hit => no (busy_iff.mpr ⟨i,hit⟩))

theorem write_allowed {n} : step ctx s (.mem (.write x n) label) = .ok next ↔
    (∀ h, (h,Source.localSlot x) ∉ s.links) ∧ next = s := by
  rw [← can_write (label := label)]
  cases allowed : writable s x label with
  | error e => simp [step,allowed]; intro bad; contradiction
  | ok u =>
    cases u
    simp [step,allowed]
    change Except.ok (ε := String) s = .ok next ↔ _
    simp [eq_comm]

theorem moved {dst} (ok : step ctx s (.mem (.move h dst) label) = .ok next) :
    next.links = transfer s.links h dst ∧ ∀ i, busy next.links i = busy s.links i := by
  cases allowed : writable s h label <;> simp [step,allowed] at ok
  · contradiction
  cases ok
  exact ⟨rfl,transfer_busy _ _ _⟩

theorem move_allowed {dst} (ok : step ctx s (.mem (.move h dst) label) = .ok next) :
    ∀ i, (i,Source.localSlot h) ∉ s.links := by
  apply (can_write (label := label)).mp
  cases allowed : writable s h label with
  | ok u => cases u; rfl
  | error e => simp [step,allowed] at ok; contradiction

theorem retired (ok : step ctx s (.mem (.free h) label) = .ok next) :
    next.links = retire s.links h ∧ ∀ i, busy next.links i = false ↔
      ∀ k, (k,Source.localSlot i) ∈ s.links → k = h := by
  cases allowed : writable s h s!"释放 {label}" <;> simp [step,allowed] at ok
  · contradiction
  cases ok
  exact ⟨rfl,fun _ => writable_after_wait⟩

theorem after_one {n : Nat} {out : Frame}
    (ok : step ctx s (.mem (.free h) label) = .ok next)
    (other : k ≠ h) (link : (k,Source.localSlot x) ∈ s.links) (name : String) :
    step ctx next (.mem (.write x n) name) ≠ .ok out := by
  intro hit
  have blocked := sibling_still_busy other link
  rw [← (retired ok).1] at blocked
  obtain ⟨_,mem⟩ := busy_iff.mp blocked
  exact (write_allowed.mp hit).1 _ mem

end Loans

namespace Run
variable {f g : Frame} {id x : Nat} {key input : Nat}

private theorem ok_bind {α β} (a : α) (fn : α → Check β) :
    ((Except.ok a : Check α) >>= fn) = fn a := rfl

private theorem ok_map {α β} (a : α) (fn : α → β) :
    (fn <$> (Except.ok a : Check α)) = .ok (fn a) := rfl

theorem launched (h : liveSlot f id = .ok key) (dep : liveSlot f x = .ok input)
    (unused : f.pending.lookup key = none) :
    ∃ g, launch f id (some x) = .ok g ∧ g.pending = (key,some input) :: f.pending ∧
      g.heap = f.heap ∧ g.env = f.env := by
  simp [launch,h,dep,unused,Option.mapM,ok_bind,ok_map]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem waited (h : liveSlot f id = .ok key) (ok : waitTask f id = .ok g) :
    g.pending = f.pending.filter (·.1 != key) ∧ g.heap = f.heap ∧ g.env = f.env ∧
    ∀ p, f.pending.lookup key = some (some p) →
      (f.heap.data p).isSome := by
  cases hit : f.pending.lookup key with
  | none => simp [waitTask,h,hit,ok_bind] at ok
  | some dep =>
    cases dep with
    | none => simp [waitTask,h,hit,ok_bind] at ok; cases ok; simp
    | some p =>
      simp [waitTask,h,hit,ok_bind] at ok
      split at ok
      · rename_i valid
        cases ok
        simpa using valid
      · contradiction

-- 参考堆上的对照性质。一次操作不得更换入口尚未等待的句柄或其输入。
def Pins (f g : Frame) : Prop :=
  ∀ k dep, (k,dep) ∈ f.pending → ∀ s, s = k ∨ dep = some s →
    g.heap.epoch s = f.heap.epoch s

theorem Pins.same (epoch : g.heap.epoch = f.heap.epoch) : Pins f g := by
  intro _ _ _ s _
  rw [epoch]

private theorem Pins.retire {slot : Nat}
    (clear : f.pending.any (fun (h,b) => h == slot || b == some slot) = false)
    (epoch : g.heap.epoch = SHITalgebra.put f.heap.epoch slot (f.heap.epoch slot + 1)) :
    Pins f g := by
  intro k dep live s endpoint
  have ne : s ≠ slot := by
    rintro rfl
    have h := List.any_eq_false.mp clear (k,dep) live
    rcases endpoint with rfl | rfl <;> simp at h
  rw [epoch]
  simp [SHITalgebra.put,ne]

theorem Pins.seal {parent root : Nat} {part : Stored}
    (ok : sealField f parent root id = .ok (part,g)) : Pins f g := by
  unfold sealField at ok
  cases src : liveSlot f id with
  | error e => rw [src] at ok; contradiction
  | ok s =>
    simp only [src,ok_bind] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    rename_i clear
    split at ok
    · cases ok
      exact retire (slot := s) (by simpa using clear) rfl
    · contradiction

theorem Pins.free {p q : SHITalgebra.E.State} (label : String)
    (rel : Matches f p) (step : p.advance [.free x] = some q)
    (used : x ∉ f.vacant) (available : Available f x) :
    ∃ out, memory f (.free x) label = .ok out ∧ Matches out q ∧ Pins f out := by
  obtain ⟨s,src,out,ok,valid,_,heap,_⟩ := free_available label rel step used available
  have val := rel.valid x s src
  obtain ⟨readers,task⟩ := available s (by simp [liveSlot,src,val]; rfl)
  refine ⟨out,ok,valid,retire (slot := s) ?_ (by rw [heap])⟩
  apply List.any_eq_false.mpr
  rintro ⟨k,d⟩ live
  have diff := List.lookup_eq_none_iff.mp task (k,d) live
  have ne := List.any_eq_false.mp readers (k,d) live
  simp at diff ne
  simp [Ne.symm diff,ne]

-- 一个区间只追踪一条持续存在的等待义务。其他任务可随时开始或结束。
inductive PendingSpan (key : Nat) (dep : Option Nat) (start : Frame) : Frame → Prop where
  | beginAt : PendingSpan key dep start start
  | step {a b} : PendingSpan key dep start a → (key,dep) ∈ a.pending →
      Pins a b → PendingSpan key dep start b

theorem PendingSpan.kept {dep : Option Nat} (span : PendingSpan key dep f g)
    {s : Nat} (endpoint : s = key ∨ dep = some s) : g.heap.epoch s = f.heap.epoch s := by
  induction span with
  | beginAt => rfl
  | step _ live pins ih => exact (pins _ _ live _ endpoint).trans ih

-- 用实际等待成功和区间证明恢复旧判据，包括没有借读输入的任务。
theorem PendingSpan.waited_same {dep : Option Nat} {out : Frame}
    (span : PendingSpan key dep f g) (src : liveSlot g id = .ok key)
    (owed : g.pending.lookup key = some dep) (ok : waitTask g id = .ok out) :
    g.heap.epoch key = f.heap.epoch key ∧
    ∀ s, dep = some s → (g.heap.data s).isSome ∧ g.heap.epoch s = f.heap.epoch s := by
  refine ⟨span.kept (.inl rfl),?_⟩
  intro s hit
  exact ⟨(waited src ok).2.2.2 s (hit ▸ owed),span.kept (.inr hit)⟩

-- 句柄可以移动。释放或改写它都要先等任务完成，即使它自己也正被借读。
theorem handle_busy {n : Nat} {dep : Option Nat} (src : liveSlot f id = .ok key)
    (active : id ∉ f.vacant) (owed : f.pending.lookup key = some dep) (label : String) :
    (memory f (.free id) label).toOption = none ∧
    (memory f (.write id n) label).toOption = none := by
  have pending : f.pending ≠ [] := by intro eq; simp [eq] at owed
  cases busy : f.pending.any (·.2 == some key) <;>
    simp only [memory,src,ok_bind,show f.vacant.contains id = false by simpa using active,
      show f.pending.isEmpty = false by simpa using pending,busy,owed] <;>
    exact ⟨rfl,rfl⟩

-- 保留错误信息和整张等待表。跟踪日志可以显示不同的参考世代。
theorem task_decisions_ignore_history (f : Frame) (id : Nat) (src : Option Nat)
    (h : SHITalgebra.Heap) (data : h.data = f.heap.data) :
    (launch {f with heap := h} id src).map Frame.pending = (launch f id src).map Frame.pending ∧
    (waitTask {f with heap := h} id).map Frame.pending = (waitTask f id).map Frame.pending := by
  have same : liveSlot {f with heap := h} = liveSlot f := by
    funext x
    simp [liveSlot,data]
  simp only [launch,waitTask,same,data]
  cases liveSlot f id with
  | error => exact ⟨rfl,rfl⟩
  | ok key =>
    simp only [ok_bind]
    constructor
    · cases src.mapM (liveSlot f) with
      | error => rfl
      | ok dep =>
        simp only [ok_bind]
        split <;> rfl
    · cases f.pending.lookup key with
      | none => rfl
      | some dep =>
        cases dep with
        | none => rfl
        | some s => simp only; split <;> rfl

theorem waitTask_iff (f : Frame) (id : Nat) :
    (∃ g, waitTask f id = .ok g) ↔
    ∃ k dep, liveSlot f id = .ok k ∧ f.pending.lookup k = some dep ∧
      ∀ s, dep = some s → (f.heap.data s).isSome := by
  constructor
  · rintro ⟨g,ok⟩
    cases h : liveSlot f id with
    | error e => unfold waitTask at ok; rw [h] at ok; contradiction
    | ok k =>
      cases hit : f.pending.lookup k with
      | none => simp [waitTask,h,hit,ok_bind] at ok
      | some d =>
        exact ⟨k,d,rfl,hit,fun s eq => (waited h ok).2.2.2 s (eq ▸ hit)⟩
  · rintro ⟨k,d,h,hit,live⟩
    cases d with
    | none => simp [waitTask,h,hit,ok_bind]; exact ⟨_,rfl⟩
    | some s => simp [waitTask,h,hit,ok_bind,live s rfl]; exact ⟨_,rfl⟩

-- pending 允许多把不同的任务句柄借读同一个输入。
theorem input_busy {n dst} (src : liveSlot f x = .ok input) (active : x ∉ f.vacant)
    (free : dst ∉ f.vacant) (live : (key,some input) ∈ f.pending) (label : String) :
    memory f (.write x n) label = .error s!"TASK_BUSY: {label}" ∧
    memory f (.move x dst) label = .error s!"TASK_BUSY: {label}" ∧
    memory f (.free x) label = .error s!"TASK_BUSY: {label}" := by
  have notNil : f.pending ≠ [] := by intro eq; simp [eq] at live
  have busy : f.pending.any (·.2 == some input) :=
    List.any_eq_true.mpr ⟨_,live,by simp⟩
  simp only [memory,src,ok_bind,show f.vacant.contains x = false by simpa using active,
    show f.vacant.contains dst = false by simpa using free,
    show f.pending.isEmpty = false by simpa using notNil,busy]
  exact ⟨rfl,rfl,rfl⟩

theorem wait_other {k : Nat} (h : liveSlot f id = .ok key) (ok : waitTask f id = .ok g)
    (other : k ≠ key) (live : (k,some input) ∈ f.pending) :
    (k,some input) ∈ g.pending := by
  rw [(waited h ok).1]
  exact List.mem_filter.mpr ⟨live,by simpa using other⟩

-- 局部摘要可以比实际执行更保守。每个实际借读者都要有相应的句柄名。
def CoversInput (links : Links) (f : Frame) (x : Nat) (input : Nat) : Prop :=
  ∀ key, (key,some input) ∈ f.pending →
    ∃ h, (h,Source.localSlot x) ∈ links ∧ liveSlot f h = .ok key

private theorem clear_of_links {links : Links}
    (readers : ∀ key, liveSlot f x = .ok key → CoversInput links f x key)
    (clear : ∀ h, (h,Source.localSlot x) ∉ links) :
    ∀ key, liveSlot f x = .ok key → f.pending.any (·.2 == some key) = false := by
  intro k hit
  apply Bool.eq_false_iff.mpr
  intro busy
  obtain ⟨⟨task,dep⟩,live,eq⟩ := List.any_eq_true.mp busy
  change (dep == some k) = true at eq
  rw [beq_iff_eq.mp eq] at live
  obtain ⟨j,link,_⟩ := readers k hit task live
  exact clear j link

-- 静态无借读，加上目标本身不欠等待，即可使用写入与释放的单步定理。
theorem available_of_writable {s : Loans.Frame} {label}
    (readers : ∀ key, liveSlot f x = .ok key → CoversInput s.links f x key)
    (ok : Loans.writable s x label = .ok ())
    (waitedSelf : ∀ key, liveSlot f x = .ok key → f.pending.lookup key = none) :
    Available f x :=
  fun k hit => ⟨clear_of_links readers (Loans.can_write.mp ok) k hit,waitedSelf k hit⟩

theorem clear_of_write {ctx : Loans.Scan} {s next : Loans.Frame} {n label}
    (cover : CoversInput s.links f x input)
    (ok : Loans.step ctx s (.mem (.write x n) label) = .ok next) :
    ∀ key, (key,some input) ∉ f.pending := by
  intro k live
  obtain ⟨h,link,_⟩ := cover k live
  exact (Loans.write_allowed.mp ok).1 h link

theorem cover_after_wait (links : Links) (cover : CoversInput links f x input)
    (h : liveSlot f id = .ok key) (ok : waitTask f id = .ok g) :
    CoversInput (retire links id) g x input := by
  obtain ⟨pending,heap,env,_⟩ := waited h ok
  intro k live
  rw [pending] at live
  obtain ⟨old,ne⟩ := List.mem_filter.mp live
  obtain ⟨i,link,hit⟩ := cover k old
  have diff : i ≠ id := by
    rintro rfl
    rw [hit] at h
    cases h
    simp at ne
  refine ⟨i,retire_iff.mpr ⟨link,diff⟩,?_⟩
  unfold liveSlot
  rw [heap,env]
  exact hit

theorem cover_after_launch {links : Links} (cover : CoversInput links f x input)
    (h : liveSlot f id = .ok key) (dep : liveSlot f x = .ok input)
    (unused : f.pending.lookup key = none) (ok : launch f id (some x) = .ok g) :
    CoversInput ((id,Source.localSlot x) :: links) g x input := by
  obtain ⟨_,run,pending,heap,env⟩ := launched h dep unused
  rw [ok] at run
  cases run
  intro k live
  rw [pending] at live
  rcases List.mem_cons.mp live with eq | old
  · cases eq
    exact ⟨id,by simp,by unfold liveSlot; rw [heap,env]; exact h⟩
  · obtain ⟨i,link,hit⟩ := cover k old
    exact ⟨i,List.mem_cons_of_mem _ link,by unfold liveSlot; rw [heap,env]; exact hit⟩

theorem cover_after_move {links : Links} {dst : Nat} (cover : CoversInput links f x input)
    (empty : f.env dst = none) (pending : g.pending = f.pending)
    (env : g.env = SHITalgebra.Owner.transfer f.env id dst) (heap : g.heap = f.heap) :
    CoversInput (transfer links id dst) g x input := by
  intro k live
  rw [pending] at live
  obtain ⟨i,link,hit⟩ := cover k live
  have ne : i ≠ dst := by
    rintro rfl
    simp [liveSlot,empty] at hit
  by_cases eq : i = id
  · subst i
    refine ⟨dst,transfer_return links id dst _ link,?_⟩
    simpa [liveSlot,env,heap,SHITalgebra.Owner.transfer,SHITalgebra.Owner.swap,
      Ne.symm ne] using hit
  · refine ⟨i,List.mem_map.mpr ⟨(i,.localSlot x),link,by simp [eq]⟩,?_⟩
    simpa [liveSlot,env,heap,SHITalgebra.Owner.transfer,SHITalgebra.Owner.swap,
      eq,ne] using hit

-- 对一个被借读的输入 x，联结静态 Move、E 单步及真实帧。任务本身也可能被借读，
-- 因此对移出名 id 另外要求覆盖其全部读者。
theorem move_linked {p q : SHITalgebra.E.State} {dst : Nat}
    {ctx : Loans.Scan} {s next : Loans.Frame} {label : String}
    (matchFrame : Matches f p) (step : p.advance [.move id dst] = some q)
    (allowed : Loans.step ctx s (.mem (.move id dst) label) = .ok next)
    (used : id ∉ f.vacant) (empty : f.env dst = none)
    (readers : ∀ key, liveSlot f id = .ok key → CoversInput s.links f id key)
    (cover : CoversInput s.links f x input) :
    ∃ out, memory f (.move id dst) label = .ok out ∧ Matches out q ∧
      CoversInput next.links out x input := by
  have clear := clear_of_links readers (Loans.move_allowed allowed)
  obtain ⟨out,run,rel,env,heap,_,_,pending,_⟩ :=
    move_available label matchFrame step used clear
  rw [(Loans.moved allowed).1]
  exact ⟨out,run,rel,cover_after_move cover empty pending env heap⟩

end Run
end Accord
