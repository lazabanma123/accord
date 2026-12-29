import Accord.IR.Fresh

/-! 实际整槽访问与 E 单步的对应。活跃读写需要真实对象。
    未激活位置只随整体移交或退出，不读写数据，也不返还分配配额。 -/

namespace Accord.Run
open SHITalgebra

variable {f : Frame} {p q : E.State} {x y s : Nat}

-- expected 只指定与本步有关的状态。日志和定期快照的变更计数不参与比较。
def Realizes (f : Frame) (i : Owner.Instr) (label : String) (q : E.State)
    (expected : Frame) : Prop :=
  ∃ out, memory f i label = .ok out ∧ Matches out q ∧
    out.env = expected.env ∧ out.heap = expected.heap ∧ out.width = expected.width ∧
    out.vacant = expected.vacant ∧ out.pending = expected.pending ∧
    out.stack = expected.stack ∧ out.exec.remaining = expected.exec.remaining ∧
    out.released = expected.released

private def logged (g : Frame) (event : String) : Frame :=
  let next := {g with exec.events := g.exec.events.map (·.push event), changes := g.changes + 1}
  if next.changes ≥ 128 then compact next else next

private theorem Realizes.loggedStep {g i label event}
    (ok : memory f i label = .ok (logged g event)) (h : Matches g q) :
    Realizes f i label q g := by
  have bound : Within {g with
    exec.events := g.exec.events.map (·.push event)
    changes := g.changes + 1} := ⟨h.names,h.data,h.epochs⟩
  unfold logged at ok
  dsimp only at ok
  rw [compact_eq bound] at ok
  split at ok <;>
    exact ⟨_,ok,⟨⟨h.names,h.data,h.epochs⟩,h.namesAgree,h.vacantUnique,h.vacantOnly,
      h.valid,h.unique⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem resolved {i} (step : p.advance [i] = some q) :
    ∃ ops, Owner.resolve p.env i = some (q.env,ops) := by
  have ev := Owner.Frame.advance_iff.mp step
  unfold Owner.evalWith at ev
  obtain ⟨⟨_,_⟩,lo,rest⟩ := Option.bind_eq_some_iff.mp ev
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  cases hit : Owner.resolve p.env i with
  | none => simp [Owner.lower,hit] at lo
  | some pair =>
    rcases pair with ⟨_,ops⟩
    simp [Owner.lower,hit] at lo
    exact ⟨ops,by rw [lo.1]⟩

private theorem active (h : Matches f p) (src : (p.env x).isSome)
    (used : x ∉ f.vacant) : ∃ s n, f.env x = some s ∧ f.heap.data s = some n := by
  have found := h.namesAgree x
  simp [Projection.domain,src,used] at found
  obtain ⟨s,hit⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨n,val⟩ := Option.isSome_iff_exists.mp (h.valid x s hit)
  exact ⟨s,n,hit,val⟩
-- 单次读取只需要一个活槽，不需要名字到槽的映射是单射。
theorem read_slot {n : Nat} (label : String) (h : Within f)
    (src : f.env x = some s) (val : f.heap.data s = some n) :
    ∃ out, memory f (.read x) label = .ok out ∧ Within out ∧
      out.env = f.env ∧ out.heap = {f.heap with acc := n} ∧ out.width = f.width ∧
      out.vacant = f.vacant ∧ out.pending = f.pending ∧
      out.stack = .scalar (decode n) :: f.stack ∧ out.exec.remaining = f.exec.remaining ∧
      out.released = f.released := by
  let next : Frame := {f with
    heap.acc := n
    stack := .scalar (decode n) :: f.stack
    exec.events := f.exec.events.map (·.push s!"R {label} = {decode n}")
    changes := f.changes + 1}
  have bound : Within next := ⟨h.names,h.data,h.epochs⟩
  have run : memory f (.read x) label =
      .ok (if 127 ≤ f.changes then compact next else next) := by
    simp [memory,Owner.evalWith,Owner.lower,Owner.resolve,src,execute,Heap.step,
      Heap.lookup,val,Heap.applyAt]
    rfl
  rw [compact_eq bound] at run
  split at run <;>
    exact ⟨_,run,⟨h.names,h.data,h.epochs⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem read_step (label : String) (h : Matches f p)
    (step : p.advance [.read x] = some q) (used : x ∉ f.vacant) :
    ∃ s n, f.env x = some s ∧ f.heap.data s = some n ∧
      Realizes f (.read x) label q
        {f with heap.acc := n, stack := .scalar (decode n) :: f.stack} := by
  obtain ⟨_,lo⟩ := resolved step
  cases hx : p.env x <;> simp [Owner.resolve,hx] at lo
  obtain ⟨s,n,src,val⟩ := active h (by simp [hx]) used
  obtain ⟨out,ok,bound,env,heap,width,vac,pend,stk,quota⟩ := read_slot label h.toWithin src val
  refine ⟨s,n,src,val,out,ok,?_,env,heap,width,vac,pend,stk,quota⟩
  refine ⟨bound,?_,vac.symm ▸ h.vacantUnique,?_,?_,?_⟩
  · intro i
    simpa [Projection.domain,← lo.1,env,vac] using h.namesAgree i
  · rw [env,vac]; exact h.vacantOnly
  · rw [env,heap]; exact h.valid
  · rw [env]; exact h.unique

private theorem below (h : Matches f p) (src : f.env x = some s) : s < f.width := by
  apply Nat.lt_of_not_ge
  intro large
  have live := h.valid x s src
  simp [h.data s large] at live

-- 写入和释放还要求对象本身未承担等待义务。其他任务可以继续执行。
def Available (f : Frame) (x : Nat) : Prop :=
  ∀ key, liveSlot f x = .ok key →
    f.pending.any (·.2 == some key) = false ∧ f.pending.lookup key = none

theorem write_available {n : Int} {vs : List Value} {placeholder : Nat} (label : String)
    (h : Matches f p) (step : p.advance [.write x placeholder] = some q)
    (used : x ∉ f.vacant) (available : Available f x) (stk : f.stack = .scalar n :: vs) :
    ∃ s, f.env x = some s ∧ Realizes f (.write x placeholder) label q
      {f with heap.data := put f.heap.data s (some (encode n)), stack := vs} := by
  obtain ⟨_,lo⟩ := resolved step
  cases hx : p.env x <;> simp [Owner.resolve,hx] at lo
  obtain ⟨s,_,src,val⟩ := active h (by simp [hx]) used
  refine ⟨s,src,Realizes.loggedStep (event := s!"W {label} = {decode (encode n)}") ?_ ?_⟩
  · obtain ⟨clear,notTask⟩ := available s (by simp [liveSlot,src,val]; rfl)
    by_cases idle : f.pending = [] <;>
      simp [memory,idle,liveSlot,src,val,clear,notTask,popInt,pop,stk,Owner.evalWith,
        Owner.lower,Owner.resolve,execute,Heap.step,Heap.lookup,Heap.applyAt,logged] <;> rfl
  · refine ⟨⟨h.names,?_,h.epochs⟩,?_,h.vacantUnique,h.vacantOnly,?_,h.unique⟩
    · intro i hi
      have lt := below h src
      change f.width ≤ i at hi
      simp [put,show i ≠ s by omega,h.data i hi]
    · intro i
      simpa [Projection.domain,← lo.1] using h.namesAgree i
    · intro i t hit
      by_cases eq : t = s <;> simp [put,eq,h.valid i t hit]

theorem write_step {n : Int} {vs : List Value} {placeholder : Nat} (label : String)
    (h : Matches f p) (step : p.advance [.write x placeholder] = some q)
    (used : x ∉ f.vacant) (idle : f.pending = []) (stk : f.stack = .scalar n :: vs) :
    ∃ s, f.env x = some s ∧ Realizes f (.write x placeholder) label q
      {f with heap.data := put f.heap.data s (some (encode n)), stack := vs} := by
  exact write_available label h step used (by simp [Available,idle]) stk

private theorem move_names (step : p.advance [.move x y] = some q) :
    (p.env x).isSome ∧ p.env y = none ∧ q.env = Owner.transfer p.env x y := by
  obtain ⟨_,lo⟩ := resolved step
  cases hx : p.env x <;> cases hy : p.env y <;> simp [Owner.resolve,hx,hy] at lo
  exact ⟨rfl,rfl,lo.1.symm⟩

theorem move_available (label : String) (h : Matches f p)
    (step : p.advance [.move x y] = some q) (used : x ∉ f.vacant)
    (available : ∀ key, liveSlot f x = .ok key → f.pending.any (·.2 == some key) = false) :
    Realizes f (.move x y) label q
      {f with env := Owner.transfer f.env x y, width := max f.width (y + 1)} := by
  obtain ⟨hx,hy,after⟩ := move_names step
  obtain ⟨s,_,src,val⟩ := active h hx used
  have dst := h.namesAgree y
  simp [Projection.domain,hy] at dst
  apply Realizes.loggedStep (event := s!"Move {label}")
  · have clear := available s (by simp [liveSlot,src,val]; rfl)
    by_cases idle : f.pending = [] <;>
      simp [memory,idle,used,dst.2,liveSlot,src,val,clear,Owner.evalWith,Owner.lower,
        Owner.resolve,dst.1,execute,logged] <;> rfl
  refine ⟨⟨?_,fun i hi => h.data i (Nat.le_trans (Nat.le_max_left _ _) hi),
    fun i hi => h.epochs i (Nat.le_trans (Nat.le_max_left _ _) hi)⟩,?_,h.vacantUnique,?_,?_,?_⟩
  · intro i hi
    change max f.width (y + 1) ≤ i at hi
    have lt : x < f.width := by
      apply Nat.lt_of_not_ge
      intro bad
      rw [h.names x bad] at src
      contradiction
    simp [Owner.transfer,Owner.swap,show i ≠ x by omega,show i ≠ y by omega,h.names i (by omega)]
  · intro i
    have same : f.vacant.contains (Owner.swap x y i) = f.vacant.contains i := by
      by_cases a : i = x <;> by_cases b : i = y <;>
        simp [Owner.swap,a,b,used,dst.2] <;> split <;> first | exact dst.2 | exact used
    have names := h.namesAgree (Owner.swap x y i)
    rw [same] at names
    simpa [Projection.domain,after,Owner.transfer] using names
  · intro i hi
    have a : i ≠ x := by rintro rfl; contradiction
    have b : i ≠ y := by rintro rfl; exact dst.2 hi
    simp [Owner.transfer,Owner.swap,a,b,h.vacantOnly i hi]
  · exact fun i t hit => h.valid (Owner.swap x y i) t hit
  · exact fun i j t a b => Function.LeftInverse.injective (Owner.swap_twice x y)
      (h.unique (Owner.swap x y i) (Owner.swap x y j) t a b)

theorem move_step (label : String) (h : Matches f p)
    (step : p.advance [.move x y] = some q) (used : x ∉ f.vacant) (idle : f.pending = []) :
    Realizes f (.move x y) label q
      {f with env := Owner.transfer f.env x y, width := max f.width (y + 1)} := by
  exact move_available label h step used (by simp [idle])

private theorem free_names (step : p.advance [.free x] = some q) :
    (p.env x).isSome ∧ q.env = put p.env x none := by
  obtain ⟨_,lo⟩ := resolved step
  cases hx : p.env x <;> simp [Owner.resolve,hx] at lo
  exact ⟨rfl,lo.1.symm⟩

theorem free_available (label : String) (h : Matches f p)
    (step : p.advance [.free x] = some q) (used : x ∉ f.vacant) (available : Available f x) :
    ∃ s, f.env x = some s ∧ Realizes f (.free x) label q
      {f with
        env := put f.env x none
        heap.data := put f.heap.data s none
        heap.epoch := put f.heap.epoch s (f.heap.epoch s + 1)
        released := f.released.insert s
        exec.remaining := if x = 0 then f.exec.remaining else f.exec.remaining.map (· + 1)} := by
  obtain ⟨hx,after⟩ := free_names step
  obtain ⟨s,_,src,val⟩ := active h hx used
  refine ⟨s,src,Realizes.loggedStep (event := s!"F {label}") ?_ ?_⟩
  · obtain ⟨clear,notTask⟩ := available s (by simp [liveSlot,src,val]; rfl)
    by_cases root : x = 0
    · subst x
      by_cases idle : f.pending = [] <;>
        simp [memory,idle,used,liveSlot,src,val,clear,notTask,Owner.evalWith,Owner.lower,
          Owner.resolve,execute,Heap.step,Heap.lookup,Heap.applyAt,logged] <;> rfl
    · by_cases idle : f.pending = [] <;>
        simp [memory,idle,used,liveSlot,src,val,clear,notTask,Owner.evalWith,Owner.lower,
          Owner.resolve,execute,Heap.step,Heap.lookup,Heap.applyAt,logged,root] <;> rfl
  have lt := below h src
  have keep (i t) (hit : put f.env x none i = some t) : i ≠ x ∧ f.env i = some t := by
    by_cases eq : i = x <;> simp [put,eq] at hit ⊢
    exact hit
  refine ⟨⟨?_,?_,?_⟩,?_,h.vacantUnique,?_,?_,?_⟩
  · intro i hi
    by_cases eq : i = x <;> simp [put,eq,h.names i hi]
  · intro i hi
    change f.width ≤ i at hi
    simp [put,show i ≠ s by omega,h.data i hi]
  · intro i hi
    change f.width ≤ i at hi
    simp [put,show i ≠ s by omega,h.epochs i hi]
  · intro i
    by_cases eq : i = x
    · simp [Projection.domain,after,put,eq,used]
    · simpa [Projection.domain,after,put,eq] using h.namesAgree i
  · intro i mem
    simp [put,h.vacantOnly i mem]
  · intro i t hit
    obtain ⟨ne,live⟩ := keep i t hit
    have other : t ≠ s := by rintro rfl; exact ne (h.unique i x _ live src)
    simp [put,other,h.valid i t live]
  · exact fun i j t a b => h.unique i j t (keep i t a).2 (keep j t b).2

theorem free_step (label : String) (h : Matches f p)
    (step : p.advance [.free x] = some q) (used : x ∉ f.vacant) (idle : f.pending = []) :
    ∃ s, f.env x = some s ∧ Realizes f (.free x) label q
      {f with
        env := put f.env x none
        heap.data := put f.heap.data s none
        heap.epoch := put f.heap.epoch s (f.heap.epoch s + 1)
        released := f.released.insert s
        exec.remaining := if x = 0 then f.exec.remaining else f.exec.remaining.map (· + 1)} := by
  exact free_available label h step used (by simp [Available,idle])

-- 未激活的位置只有一个名字，不从实际堆取槽。
theorem vacant_step {hint} (h : Matches f p) (step : p.advance [.create x hint 0] = some q) :
    x ∉ f.vacant ∧ f.env x = none ∧ Matches {f with vacant := x :: f.vacant} q := by
  obtain ⟨before,after⟩ := create_names step
  have empty := h.namesAgree x
  simp [Projection.domain,before] at empty
  refine ⟨empty.2,empty.1,⟨h.names,h.data,h.epochs⟩,?_,
    List.nodup_cons.mpr ⟨empty.2,h.vacantUnique⟩,?_,h.valid,h.unique⟩
  · intro i
    by_cases eq : i = x
    · simp [Projection.domain,after,put,eq]
    · simpa [Projection.domain,after,put,eq] using h.namesAgree i
  · intro i mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact empty.1
    · exact h.vacantOnly i old

theorem vacant_move (label : String) (h : Matches f p)
    (step : p.advance [.move x y] = some q) (vac : x ∈ f.vacant) :
    Realizes f (.move x y) label q {f with vacant := y :: f.vacant.erase x} := by
  obtain ⟨_,hy,after⟩ := move_names step
  have dst := h.namesAgree y
  simp [Projection.domain,hy] at dst
  have ne : y ≠ x := by rintro rfl; exact dst.2 vac
  refine ⟨{f with vacant := y :: f.vacant.erase x},?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · simp [memory,vac,dst.1,dst.2]; rfl
  refine ⟨⟨h.names,h.data,h.epochs⟩,?_,List.nodup_cons.mpr ⟨?_,h.vacantUnique.erase x⟩,
    ?_,h.valid,h.unique⟩
  · intro i
    by_cases a : i = x
    · simp [Projection.domain,after,Owner.transfer,Owner.swap,hy,a,h.vacantOnly x vac,
        Ne.symm ne,h.vacantUnique.not_mem_erase]
    by_cases b : i = y
    · have src := h.namesAgree x
      simp [Projection.domain,vac] at src
      simp [Projection.domain,after,Owner.transfer,Owner.swap,b,ne,src]
    · simpa [Projection.domain,after,Owner.transfer,Owner.swap,a,b,h.vacantUnique.mem_erase_iff]
        using h.namesAgree i
  · exact fun hit => dst.2 (List.mem_of_mem_erase hit)
  · intro i mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact dst.1
    · exact h.vacantOnly i (List.mem_of_mem_erase old)

theorem vacant_free (label : String) (h : Matches f p)
    (step : p.advance [.free x] = some q) (vac : x ∈ f.vacant) :
    Realizes f (.free x) label q {f with vacant := f.vacant.erase x} := by
  have after := (free_names step).2
  refine ⟨{f with vacant := f.vacant.erase x},?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · simp [memory,vac]; rfl
  refine ⟨⟨h.names,h.data,h.epochs⟩,?_,h.vacantUnique.erase x,
    fun i mem => h.vacantOnly i (List.mem_of_mem_erase mem),h.valid,h.unique⟩
  intro i
  by_cases eq : i = x
  · simp [Projection.domain,after,put,eq,h.vacantOnly x vac,h.vacantUnique.not_mem_erase]
  · simpa [Projection.domain,after,put,eq,h.vacantUnique.mem_erase_iff] using h.namesAgree i

-- 投影接受访问不能单独保证存在载荷。下列结论不需要投影拒绝这一步。
theorem vacant_read_denied (label : String) (h : Matches f p) (vac : x ∈ f.vacant) :
    (memory f (.read x) label).toOption = none := by
  simp [memory,Owner.evalWith,Owner.lower,Owner.resolve,h.vacantOnly x vac]
  rfl

theorem vacant_write_denied {n : Int} {vs : List Value} (label : String) (h : Matches f p)
    (vac : x ∈ f.vacant) (idle : f.pending = []) (stk : f.stack = .scalar n :: vs) :
    (memory f (.write x 0) label).toOption = none := by
  simp [memory,idle,popInt,pop,stk,Owner.evalWith,Owner.lower,Owner.resolve,h.vacantOnly x vac]
  rfl

end Accord.Run
