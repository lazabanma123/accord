import Accord.IR.SharedCall

/-! 验证跨帧返回的两次扫描，区分未移交的旧对象和需要接管的对象。
    从执行器的 leave 推出任意数量堆实参与结果列的接管义务，另核对具体写回位置。 -/
namespace Accord.Run
open SHITalgebra

namespace Return
variable {a b f : Frame} {ps hs seen next : List Nat} {i s : Nat}

-- 仅用于和参考堆对照。a 是共享堆调用的入口，b 是当前子帧。
structure Records (a b : Frame) : Prop where
  mono : ∀ i, a.heap.epoch i ≤ b.heap.epoch i
  kept : ∀ i, i ∉ b.released ↔ b.heap.epoch i = a.heap.epoch i

theorem Records.start (epoch : b.heap.epoch = a.heap.epoch) (empty : b.released = {}) :
    Records a b := by
  constructor <;> simp [epoch,empty]

theorem Records.same (h : Records a b) (epoch : f.heap.epoch = b.heap.epoch)
    (slots : f.released = b.released) : Records a f := by
  constructor
  · rw [epoch]; exact h.mono
  · rw [slots,epoch]; exact h.kept

-- F 和移入 Owned 的字段都使槽失效。重复腾空同一槽只留一条记录。
theorem Records.retire (h : Records a b)
    (epoch : f.heap.epoch = put b.heap.epoch s (b.heap.epoch s + 1))
    (slots : f.released = b.released.insert s) : Records a f := by
  constructor
  · intro i
    rw [epoch]
    have := h.mono i
    by_cases e : i = s <;> simp [put,e] <;> subst_vars <;> omega
  · intro i
    rw [slots,epoch]
    by_cases e : i = s
    · subst i
      have := h.mono s
      simp [put]; omega
    · simp [put,e,Ne.symm e,h.kept]

theorem Records.append {mid : Frame} (outer : Records a mid) (inner : Records mid b)
    (epoch : f.heap.epoch = b.heap.epoch) (slots : f.released = mid.released ∪ b.released) :
    Records a f := by
  constructor
  · intro i
    rw [epoch]
    exact Nat.le_trans (outer.mono i) (inner.mono i)
  · intro i
    have := outer.mono i
    have := inner.mono i
    have union : i ∈ mid.released ∪ b.released ↔ i ∈ mid.released ∨ i ∈ b.released :=
      Std.HashSet.mem_union_iff (m₁ := mid.released) (m₂ := b.released) (k := i)
    rw [epoch,slots,union,not_or,outer.kept,inner.kept]
    omega

theorem Records.guard_eq (h : Records a b) (i : Nat) :
    (a.heap.data i == b.heap.data i && !b.released.contains i) =
    (a.heap.data i == b.heap.data i && a.heap.epoch i == b.heap.epoch i) := by
  apply Bool.eq_iff_iff.mpr
  simp [h.kept]
  exact fun _ => eq_comm

theorem Records.free {p q : E.State} {x : Nat} (label : String)
    (h : Records a b) (rel : Matches b p) (step : p.advance [.free x] = some q)
    (used : x ∉ b.vacant) (available : Available b x) :
    ∃ out, memory b (.free x) label = .ok out ∧ Matches out q ∧ Records a out := by
  obtain ⟨s,_,out,ok,valid,_,heap,_,_,_,_,_,slots⟩ := free_available label rel step used available
  exact ⟨out,ok,valid,h.retire (s := s) (by rw [heap]) slots⟩

theorem Records.create {p q : E.State} {x hint : Nat} {n : Int} {vs : List Value}
    (label : String) (h : Records a b) (rel : Matches b p)
    (step : p.advance [.create x hint 0] = some q) (ne : x ≠ 0)
    (stk : b.stack = .scalar n :: vs) (room : b.exec.remaining ≠ some 0) :
    ∃ out, memory b (.create x (freeSlot b) 0) label = .ok out ∧ Matches out q ∧ Records a out := by
  obtain ⟨out,ok,valid,_,heap,_,_,slots⟩ := fresh label rel step ne stk room
  exact ⟨out,ok,valid,h.same (by rw [heap]) slots⟩

def MustReturn (a : Frame) (hs : List Nat) (s : Nat) := s ∈ hs ∨ a.heap.data s = none

structure Safe (a b f : Frame) (ps hs : List Nat) (i : Nat) : Prop where
  port : (b.env i).isSome → i ∈ ps
  kept : (a.heap.data i).isSome → i ∉ hs →
    a.heap.data i = b.heap.data i ∧ i ∉ b.released
  live : ∀ s, f.env i = some s → (b.heap.data s).isSome

theorem returnName_ok (ok : returnName a b f ps hs i seen = .ok next) :
    Safe a b f ps hs i ∧
    (∀ s, s ∈ next ↔ s ∈ seen ∨ (f.env i = some s ∧ MustReturn a hs s)) ∧
    (∀ s, f.env i = some s → MustReturn a hs s → s ∉ seen) := by
  unfold returnName at ok
  split at ok
  · contradiction
  rename_i port
  split at ok
  · contradiction
  rename_i kept
  have p : (b.env i).isSome → i ∈ ps := by simpa using port
  have k : (a.heap.data i).isSome → i ∉ hs →
      a.heap.data i = b.heap.data i ∧ i ∉ b.released := by
    intro live ne
    simpa [live,ne] using kept
  cases e : f.env i with
  | none =>
    simp [e] at ok
    subst next
    exact ⟨⟨p,k,by simp [e]⟩,by simp⟩
  | some slot =>
    rw [e] at ok
    simp only at ok
    split at ok
    · contradiction
    rename_i live
    have safe : Safe a b f ps hs i := by
      refine ⟨p,k,?_⟩
      simpa [e,Option.isSome_iff_ne_none] using live
    split at ok
    · rename_i want
      split at ok
      · contradiction
      rename_i fresh
      cases ok
      have req : MustReturn a hs slot := by simpa [MustReturn] using want
      refine ⟨safe,?_,?_⟩
      · intro j
        by_cases eq : j = slot
        · simp [eq,req]
        · simp [eq,Ne.symm eq]
      · simpa [e,req] using fresh
    · rename_i no
      cases ok
      have free : ¬ MustReturn a hs slot := by simpa [MustReturn] using no
      exact ⟨safe,by simp [free]⟩

private structure Scan (a b f : Frame) (ps hs xs seen last : List Nat) : Prop where
  safe : ∀ i ∈ xs, Safe a b f ps hs i
  cover : ∀ s, s ∈ last ↔ s ∈ seen ∨
    (MustReturn a hs s ∧ ∃ i ∈ xs, f.env i = some s)
  disjoint : ∀ s ∈ seen, MustReturn a hs s → ∀ i ∈ xs, f.env i ≠ some s
  unique : ∀ s, MustReturn a hs s → ∀ i ∈ xs, ∀ j ∈ xs,
    f.env i = some s → f.env j = some s → i = j

private theorem scan {xs last : List Nat}
    (ok : (forIn xs seen fun i acc => do
      let next ← returnName a b f ps hs i acc
      pure (ForInStep.yield next)) = .ok last) : Scan a b f ps hs xs seen last := by
  induction xs generalizing seen with
  | nil =>
    change Except.ok (ε := String) seen = .ok last at ok
    cases ok
    constructor <;> simp
  | cons i xs ih =>
    rw [List.forIn_cons] at ok
    cases hit : returnName a b f ps hs i seen with
    | error e => rw [hit] at ok; contradiction
    | ok next =>
      rw [hit] at ok
      have tail := ih (seen := next) ok
      obtain ⟨safe,more,fresh⟩ := returnName_ok hit
      refine ⟨?_,?_,?_,?_⟩
      · simpa using And.intro safe tail.safe
      · intro s
        rw [tail.cover,more]
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
        grind
      · intro s old r j mem eq
        rcases List.mem_cons.mp mem with rfl | inside
        · exact fresh s eq r old
        · exact tail.disjoint s ((more s).mpr (.inl old)) r j inside eq
      · intro s r j hj k hk u v
        have noOther (eq : f.env i = some s) :=
          tail.disjoint s ((more s).mpr (.inr ⟨eq,r⟩)) r
        rcases List.mem_cons.mp hj with rfl | jmem <;>
          rcases List.mem_cons.mp hk with rfl | kmem
        · rfl
        · exact (noOther u _ kmem v).elim
        · exact (noOther v _ jmem u).elim
        · exact tail.unique s r j jmem k kmem u v

private theorem claimed {xs : List Nat}
    (ok : (forIn (m := Check) xs PUnit.unit fun s _ =>
      if unclaimed a b hs seen s then do
        throw "LEAK: 调用结果未接管"
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit) :
    ∀ s ∈ xs, (b.heap.data s).isSome → MustReturn a hs s → s ∈ seen := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.forIn_cons] at ok
    split at ok
    · contradiction
    rename_i good
    intro s mem live req
    rcases List.mem_cons.mp mem with rfl | rest
    · simp [unclaimed,live,or_comm] at good
      exact good req
    · exact ih ok s rest live req

structure Balanced (a b f : Frame) (ps hs : List Nat) (width : Nat) : Prop where
  names : ∀ i, i < width → Safe a b f ps hs i
  returned : ∀ s, s < width → (b.heap.data s).isSome → MustReturn a hs s →
    ∃ i, i < width ∧ f.env i = some s ∧ ∀ j, j < width → f.env j = some s → i = j

private theorem bind_ok {α β} {x : Check α} {fn : α → Check β} {v}
    (ok : (x >>= fn) = .ok v) : ∃ y, x = .ok y ∧ fn y = .ok v := by
  cases x with
  | error e => contradiction
  | ok y => exact ⟨y,rfl,ok⟩

theorem resume_balanced {out : Frame} (ok : resume a b f ps hs = .ok out) :
    Balanced a b f ps hs (max f.width b.width) := by
  simp only [resume,Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  obtain ⟨ys,first,rest⟩ := bind_ok ok
  obtain ⟨⟨⟩,second,_⟩ := bind_ok rest
  have h := scan first
  have done := claimed second
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,
    ← List.range_eq_range'] at h done
  refine ⟨fun i hi => h.safe i (List.mem_range.mpr hi),?_⟩
  intro s lt live req
  have hit := done s (List.mem_range.mpr lt) live req
  obtain ⟨i,mem,eq⟩ := ((h.cover s).mp hit).resolve_left (by simp) |>.2
  exact ⟨i,List.mem_range.mp mem,eq,fun j hj same =>
    h.unique s req i mem j (List.mem_range.mpr hj) eq same⟩

-- 从实际返回扫描恢复原来的参考堆结论。
theorem Records.resume_intact {out : Frame} (h : Records a b)
    (ok : resume a b f ps hs = .ok out) (lt : i < max f.width b.width)
    (live : (a.heap.data i).isSome) (unhanded : i ∉ hs) :
    a.heap.data i = b.heap.data i ∧ a.heap.epoch i = b.heap.epoch i := by
  obtain ⟨data,kept⟩ := ((resume_balanced ok).names i lt).kept live unhanded
  exact ⟨data,((h.kept i).mp kept).symm⟩

-- 返回的两轮扫描可以独立更换调用双方的参考堆历史。
theorem scans_ignore_history (a b f : Frame) (ps hs seen : List Nat) (i : Nat)
    (h k : Heap) (left : h.data = a.heap.data) (right : k.data = b.heap.data) :
    returnName {a with heap := h} {b with heap := k} f ps hs i seen =
      returnName a b f ps hs i seen ∧
    unclaimed {a with heap := h} {b with heap := k} hs seen i = unclaimed a b hs seen i := by
  simp [returnName,unclaimed,left,right]

theorem resume_state {out : Frame} (h : Within b)
    (names : ∀ i, max f.width b.width ≤ i → f.env i = none)
    (ok : resume a b f ps hs = .ok out) :
    out.heap = b.heap ∧ out.env = f.env ∧ out.pending = b.pending ∧
    out.vacant = f.vacant ∧ out.stack = f.stack ∧ out.width = max f.width b.width ∧
    out.released = a.released ∪ b.released := by
  unfold resume at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  obtain ⟨⟨⟩,_,last⟩ := bind_ok rest
  let g := {f with
    width := max f.width b.width, trees := b.trees, pending := b.pending,
    heap := b.heap, released := a.released ∪ b.released, changes := b.changes + 1}
  have bound : Within g :=
    ⟨names,fun i hi => h.data i (Nat.le_trans (Nat.le_max_right _ _) hi),
      fun i hi => h.epochs i (Nat.le_trans (Nat.le_max_right _ _) hi)⟩
  change Except.ok (ε := String) (if g.changes ≥ 128 then compact g else g) = .ok out at last
  rw [compact_eq bound] at last
  split at last <;> rw [← Except.ok.inj last] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- 交接点沿用被调帧的运行环境和容器，不能把它们重置为调用前的状态。 -/
theorem resume_payload {out : Frame} (ok : resume a b f ps hs = .ok out) :
    out.exec = f.exec ∧ out.trees = b.trees := by
  unfold resume at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  obtain ⟨⟨⟩,_,last⟩ := bind_ok rest
  dsimp only at last
  split at last <;> cases last <;> exact ⟨rfl,rfl⟩

theorem Records.resume_keeps {root out : Frame} (outer : Records root a) (inner : Records a b)
    (h : Within b) (names : ∀ i, max f.width b.width ≤ i → f.env i = none)
    (ok : resume a b f ps hs = .ok out) : Records root out := by
  obtain ⟨heap,_,_,_,_,_,slots⟩ := resume_state h names ok
  exact outer.append inner (by rw [heap]) slots

variable {x y t : Nat} {v : Value}

-- 已激活的名字本来就在扫描范围内，写回同名实参不改变宽度。
private theorem existing_name (h : Within a) (src : a.env x = some s) :
    max a.width (x+1) = a.width := by
  apply Nat.max_eq_left
  apply Nat.lt_of_not_ge
  intro ge
  rw [h.names x ge] at src
  contradiction

theorem leave_shared (src : a.env x = some s) (dst : a.env y = some t)
    (vx : x ∉ a.vacant) (vy : y ∉ a.vacant) (args : b.env 1 = some s) (args' : b.env 2 = some t)
    (noneLeft : b.vacant = []) (plain : b.bundle = none) (root : b.env 0 = some 0)
    (exit : b.exit = some .returned) (stack : b.stack = []) (val : b.result = some v) :
    leave a b [(.shared,x),(.shared,y)] none none none =
      resume a b {a with
        exec := b.exec, stack := v :: a.stack,
        width := max (max a.width (x+1)) (y+1)} [2,1,0] [] := by
  have first : Std.Stream.next? (Std.toStream [:2]) = some (0,Std.toStream [1:2]) := rfl
  have last : Std.Stream.next? (Std.toStream [1:2]) = some (1,Std.toStream [2:2]) := rfl
  have putBack (i z) (hit : a.env i = some z) : put a.env i (some z) = a.env := by
    funext j; by_cases eq : j = i <;> simp [put,eq,hit]
  simp [leave,ResultPorts.compatible,plain,src,dst,args,args',noneLeft,root,exit,stack,val,first,last,Passing.heap,
    Passing.exclusive,show (Passing.shared == .update) = false by rfl,
    show (Passing.shared == .taken) = false by rfl,show (Passing.shared == .shared) = true by rfl,
    List.erase_of_not_mem vx,List.erase_of_not_mem vy,putBack _ _ src,putBack _ _ dst,
    show (Exit.returned == .returned) = true by rfl]

theorem shared_kept {out : Frame} (ha : Within a) (hb : Within b)
    (src : a.env x = some s) (dst : a.env y = some t) (vx : x ∉ a.vacant) (vy : y ∉ a.vacant)
    (noneLeft : b.vacant = []) (plain : b.bundle = none) (root : b.env 0 = some 0)
    (exit : b.exit = some .returned) (stack : b.stack = []) (val : b.result = some v)
    (ok : leave a b [(.shared,x),(.shared,y)] none none none = .ok out) :
    b.env 1 = some s ∧ b.env 2 = some t ∧ out.env = a.env ∧ out.stack = v :: a.stack ∧
      ∀ i, (a.heap.data i).isSome →
        out.heap.data i = a.heap.data i ∧ i ∉ b.released := by
  have both : b.env 1 = some s ∧ b.env 2 = some t := by
    have first : Std.Stream.next? (Std.toStream [:2]) = some (0,Std.toStream [1:2]) := rfl
    have last : Std.Stream.next? (Std.toStream [1:2]) = some (1,Std.toStream [2:2]) := rfl
    simp [leave,ResultPorts.compatible,plain,src,dst,noneLeft,root,exit,stack,val,first,Passing.heap,
      Passing.exclusive,show (Passing.shared == .update) = false by rfl,
      show (Passing.shared == .taken) = false by rfl,show (Passing.shared == .shared) = true by rfl,
      show (Exit.returned == .returned) = true by rfl] at ok
    cases left : b.env 1 with
    | none => rw [left] at ok; contradiction
    | some l =>
      rw [left] at ok
      by_cases a1 : l = s
      · subst l
        simp [last] at ok
        cases right : b.env 2 with
        | none => rw [right] at ok; contradiction
        | some r =>
          rw [right] at ok
          by_cases a2 : r = t
          · simp [a2]
          · simp [a2] at ok; contradiction
      · simp [a1] at ok; contradiction
  rw [leave_shared src dst vx vy both.1 both.2 noneLeft plain root exit stack val,
    existing_name ha src,existing_name ha dst] at ok
  have names : ∀ i, max a.width b.width ≤ i → a.env i = none :=
    fun i hi => ha.names i (Nat.le_trans (Nat.le_max_left _ _) hi)
  obtain ⟨heap,env,_,_,stk,_⟩ := resume_state (f := {a with exec := b.exec, stack := v :: a.stack}) hb names ok
  refine ⟨both.1,both.2,env,stk,?_⟩
  intro i live
  have lt : i < max a.width b.width := by
    apply Nat.lt_of_not_ge
    intro ge
    simp [ha.data i (by omega)] at live
  have eq := ((resume_balanced ok).names i lt).kept live (by simp)
  rw [heap]
  exact ⟨eq.1.symm,eq.2⟩

-- renew 一类原位写回参数允许更换槽。只把原实参槽标为已移交。
theorem leave_owned (src : a.env x = some s) (vx : x ∉ a.vacant)
    (bound : b.env 1 = some t) (noneLeft : b.vacant = []) (plain : b.bundle = none)
    (root : b.env 0 = some 0) (exit : b.exit = some .returned) (stack : b.stack = [])
    (val : b.result = some v) :
    leave a b [(.owned,x)] none none none =
      resume a b {a with
        exec := b.exec, env := put a.env x (some t), stack := v :: a.stack,
        width := max a.width (x+1)}
        [1,0] [s] := by
  have first : Std.Stream.next? (Std.toStream [:1]) = some (0,Std.toStream [1:1]) := rfl
  simp [leave,ResultPorts.compatible,plain,src,bound,noneLeft,root,exit,stack,val,first,Passing.heap,
    Passing.exclusive,show (Passing.owned == .update) = false by rfl,
    show (Passing.owned == .shared) = false by rfl,
    show (Passing.owned == .taken) = false by rfl,List.erase_of_not_mem vx,
    show (Exit.returned == .returned) = true by rfl]

-- 两个活跃的 mut 参数按位置写回。出口槽 u、w 不要求等于入口槽 s、t。
theorem leave_owned_pair {u w : Nat}
    (src : a.env x = some s) (dst : a.env y = some t) (vx : x ∉ a.vacant) (vy : y ∉ a.vacant)
    (left : b.env 1 = some u) (right : b.env 2 = some w)
    (noneLeft : b.vacant = []) (plain : b.bundle = none) (root : b.env 0 = some 0)
    (exit : b.exit = some .returned) (stack : b.stack = []) (val : b.result = some v) :
    leave a b [(.owned,x),(.owned,y)] none none none =
      resume a b {a with
        exec := b.exec, env := put (put a.env x (some u)) y (some w), stack := v :: a.stack,
        width := max (max a.width (x+1)) (y+1)}
        [2,1,0] [t,s] := by
  have first : Std.Stream.next? (Std.toStream [:2]) = some (0,Std.toStream [1:2]) := rfl
  have last : Std.Stream.next? (Std.toStream [1:2]) = some (1,Std.toStream [2:2]) := rfl
  simp [leave,ResultPorts.compatible,plain,src,dst,left,right,noneLeft,root,exit,stack,val,first,last,Passing.heap,
    Passing.exclusive,show (Passing.owned == .update) = false by rfl,
    show (Passing.owned == .taken) = false by rfl,show (Passing.owned == .shared) = false by rfl,
    List.erase_of_not_mem vx,List.erase_of_not_mem vy,
    show (Exit.returned == .returned) = true by rfl]

-- 交换后原位置各自接管对方的槽，其余名字不变。完整性仍由 resume 检查。
theorem swap_owned {out : Frame} (ha : Within a) (hb : Within b)
    (src : a.env x = some s) (dst : a.env y = some t) (vx : x ∉ a.vacant) (vy : y ∉ a.vacant)
    (left : b.env 1 = some t) (right : b.env 2 = some s)
    (noneLeft : b.vacant = []) (plain : b.bundle = none) (root : b.env 0 = some 0)
    (exit : b.exit = some .returned) (stack : b.stack = []) (val : b.result = some v)
    (ok : leave a b [(.owned,x),(.owned,y)] none none none = .ok out) :
    out.env = Owner.transfer a.env x y ∧ out.heap = b.heap ∧ out.stack = v :: a.stack := by
  rw [leave_owned_pair src dst vx vy left right noneLeft plain root exit stack val,
    existing_name ha src,existing_name ha dst] at ok
  have names : ∀ i, max a.width b.width ≤ i → put (put a.env x (some t)) y (some s) i = none := by
    intro i hi
    have absent := ha.names i (Nat.le_trans (Nat.le_max_left _ _) hi)
    have nx : i ≠ x := by rintro rfl; simp [absent] at src
    have ny : i ≠ y := by rintro rfl; simp [absent] at dst
    simp [put,nx,ny,absent]
  obtain ⟨heap,env,_,_,stk,_⟩ := resume_state hb names ok
  refine ⟨env.trans ?_,heap,stk⟩
  change put (put a.env x (some t)) y (some s) = Owner.transfer a.env x y
  rw [← src,← dst]
  funext i
  by_cases iy : i = y
  · subst i
    by_cases yx : y = x <;> simp [put,Owner.transfer,Owner.swap,yx]
  · by_cases ix : i = x
    · subst i; simp [put,Owner.transfer,Owner.swap,iy]
    · simp [put,Owner.transfer,Owner.swap,iy,ix]

-- 同一个返回列在不同变体下可以是实际对象，也可以只有未激活标记。
theorem leave_field {out : Frame} (bundle : b.bundle = some [(x,.ownedI32)])
    (root : b.env 0 = some 0) (exit : b.exit = some .returned) (stack : b.stack = [])
    (val : b.result = some v) (shape : (b.vacant = [] ∧ b.env x = some s) ∨
      (b.vacant = [x] ∧ b.env x = none))
    (ok : leave a b [] none none (some [(y,.ownedI32)]) = .ok out) :
      (if b.vacant.contains x then
        resume a b {a with exec := b.exec, vacant := y :: a.vacant} [0] []
      else
        resume a b {a with
          exec := b.exec, env := put a.env y (some s), width := max a.width (y+1)} [x,0] []) = .ok out := by
  have first : Std.Stream.next? (Std.toStream [(y,Ty.ownedI32)]) =
      some ((y,Ty.ownedI32),Std.toStream ([] : List (Nat × Ty))) := rfl
  cases cmp : (Ty.ownedI32 == Ty.ownedI32) <;> rcases shape with ⟨vac,env⟩ | ⟨vac,env⟩ <;>
    simp [leave,ResultPorts.compatible,ResultPorts.sameTypes,bundle,first,cmp,root,exit,stack,val,vac,env,Ty.resource,
      show (Exit.returned == .returned) = true by rfl] at ok ⊢ <;> first | exact ok | contradiction

-- 先从 leave 的两次遍历恢复移交集合和名字范围，再应用 resume_balanced。
-- 第一轮按形参位置扫描。第二轮只扩充接收位置，不改变已交出的槽。
private def Bounded (f : Frame) := ∀ i, f.width ≤ i → f.env i = none

private theorem beyond {f : Frame} (h : Bounded f) {j x : Nat} {s : Option Nat}
    (hj : max f.width (x+1) ≤ j) : put f.env x s j = none := by
  have ne : j ≠ x := by omega
  simpa [put,ne] using h j (by omega)

private def collect (a : Frame) (hs : List Nat) (arg : Passing × Nat) : List Nat :=
  if arg.1.heap && arg.1.exclusive then (a.env arg.2).toList ++ hs else hs

-- leave 的循环状态依次是帧、出口、移交槽、未激活位置和参数下标流。
private abbrev Input := Frame × List Nat × List Nat × List Nat × Std.Legacy.Range

private def ValidInput (a b f : Frame) :=
  a.width ≤ f.width ∧ Bounded f ∧ f.exec = b.exec

private theorem inputs {xs : List (Passing × Nat)} {step : Passing × Nat → Input → Check (ForInStep Input)}
    {u : Input} {r : Input} {pos stop : Nat}
    (ok : forIn xs u step = .ok r)
    (fit : pos + xs.length = stop) (stream : u.2.2.2.2 = [pos:stop]) (bound : ValidInput a b u.1)
    (each : ∀ arg ∈ xs, ∀ (p : Input) i tail, Std.Stream.next? p.2.2.2.2 = some (i,tail) →
      ValidInput a b p.1 → ∀ t, step arg p = .ok t →
      ∃ q, t = .yield q ∧ q.2.2.2.2 = tail ∧ ValidInput a b q.1 ∧ q.2.2.1 = collect a p.2.2.1 arg) :
    ValidInput a b r.1 ∧ r.2.2.1 = xs.foldl (collect a) u.2.2.1 := by
  induction xs generalizing u pos with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    exact ⟨bound,rfl⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := bind_ok ok
    have next : Std.Stream.next? u.2.2.2.2 = some (pos,[pos+1:stop]) := by
      rw [stream]
      change (if pos < stop then _ else _) = _
      rw [ite_eq_left (by simp at fit; omega : pos < stop)]
    obtain ⟨q,rfl,tail,safe,eq⟩ := each x (by simp) u _ _ next bound t one
    have h := ih (u := q) (pos := pos+1) rest (by simp at fit; omega) tail safe
      (fun arg mem => each arg (List.mem_cons_of_mem _ mem))
    rw [List.foldl_cons,← eq]
    exact h

-- 字段循环可能在配对流耗尽时停止，两个出口都要维持不变量。
private theorem fields {α β} {xs : List α} {step : α → β → Check (ForInStep β)}
    {u r : β} (P : β → Prop) (start : P u) (ok : forIn xs u step = .ok r)
    (each : ∀ x p, P p → ∀ t, step x p = .ok t → P t.value) : P r := by
  induction xs generalizing u with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := bind_ok ok
    have h := each x u start t one
    cases t with
    | done q => cases rest; exact h
    | yield q => exact ih h rest

variable {args : List (Passing × Nat)} {output target : Option Nat}
  {outputs : Option (List (Nat × Ty))} {out : Frame}

-- 这里直接分解执行器，保留缺失参数、布局不符和失效共享等失败分支。
private theorem prepare (ha : Within a)
    (cross : (outputs.isSome || output.isSome || args.any (·.1.heap)) = true)
    (ok : leave a b args output target outputs = .ok out) :
    ∃ f ps, ValidInput a b f ∧ resume a b f ps (args.foldl (collect a) []) = .ok out := by
  by_cases layout : ResultPorts.compatible b.bundle outputs = true
  case neg => simp only [leave,layout] at ok; contradiction
  simp only [leave,layout,↓reduceIte] at ok
  obtain ⟨u,one,rest⟩ := bind_ok ok
  obtain ⟨bound,handed⟩ := inputs (a := a) (b := b) (pos := 0) (stop := args.length)
    one (by simp) rfl ⟨Nat.le_refl _,ha.names,rfl⟩ (by
      rintro ⟨m,x⟩ _ p i tail next hp t hit
      dsimp only at hit
      rw [next] at hit
      clear ok one rest
      cases m <;> simp (config := {ground := true}) only [Passing.heap, Passing.exclusive, collect, Bool.true_and,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hit ⊢
      all_goals
        repeat' first | contradiction | split at hit
        all_goals
          cases hit
          refine ⟨_,rfl,rfl,?_,rfl⟩
          try exact hp
        all_goals
          first
          | exact ⟨Nat.le_trans hp.1 (Nat.le_max_left _ _),(fun _ hj => beyond hp.2.1 hj),hp.2.2⟩
          | refine ⟨hp.1,(fun j hj => ?_),hp.2.2⟩
            simp [put,hp.2.1 j hj])
  obtain ⟨v,two,last⟩ := bind_ok rest
  have final := fields (fun (z : Frame × List Nat × List Nat × List (Nat × Ty)) => ValidInput a b z.1) bound two (by
    intro arg p hp t hit
    clear ok one rest two last
    repeat' first | contradiction | split at hit
    all_goals
      cases hit
      try exact hp
    all_goals
      refine ⟨Nat.le_trans hp.1 (Nat.le_max_left _ _),?_,hp.2.2⟩
      intro j hj
      simp only [ForInStep.value] at hj ⊢
      exact beyond hp.2.1 hj)
  clear ok one rest two
  simp only [cross, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at last
  rw [← handed]
  repeat' first | contradiction | split at last
  all_goals
    refine ⟨_,_,?_,last⟩
    try exact final
  all_goals exact ⟨Nat.le_trans final.1 (Nat.le_max_left _ _), (fun _ hj => beyond final.2.1 hj),final.2.2⟩

/-- 入口的堆槽经 mut 或按值 Move 交给子调用。共享读和标量写回不在其中。 -/
def Handed (a : Frame) (args : List (Passing × Nat)) (s : Nat) : Prop :=
  ∃ m x, (m,x) ∈ args ∧ m.heap ∧ m.exclusive ∧ a.env x = some s

private theorem collected (s : Nat) :
    s ∈ args.foldl (collect a) hs ↔ Handed a args s ∨ s ∈ hs := by
  induction args generalizing hs with
  | nil => simp [Handed]
  | cons arg xs ih =>
    rcases arg with ⟨m,x⟩
    rw [List.foldl_cons,ih]
    simp [Handed,collect, List.mem_cons, or_and_right, exists_or]
    split <;> (try simp only [List.mem_append,Option.mem_toList]) <;> grind

-- 把任意位置的 mut 改成按值移交，对原槽承担相同的接管义务。
theorem handed_owned_iff_taken (pre post : List (Passing × Nat)) (x s : Nat) :
    Handed a (pre ++ (.owned,x) :: post) s ↔ Handed a (pre ++ (.taken,x) :: post) s := by
  simp [Handed, List.mem_cons, or_and_right, exists_or, and_assoc, Passing.heap, Passing.exclusive]

-- Handoff 只约束槽的接管，不指定谁获得哪个槽。
structure Handoff (a b out : Frame) (args : List (Passing × Nat)) : Prop where
  heap : out.heap = b.heap
  live : ∀ i s, out.env i = some s → (out.heap.data s).isSome
  kept : ∀ s, (a.heap.data s).isSome → ¬ Handed a args s →
    a.heap.data s = out.heap.data s ∧ s ∉ b.released
  unique : ∀ s, (out.heap.data s).isSome → Handed a args s ∨ a.heap.data s = none →
    ∃ i, out.env i = some s ∧ ∀ j, out.env j = some s → i = j

theorem handoff_owned_iff_taken (pre post : List (Passing × Nat)) (x : Nat) :
    Handoff a b out (pre ++ (.owned,x) :: post) ↔ Handoff a b out (pre ++ (.taken,x) :: post) := by
  constructor <;> intro h <;> refine ⟨h.heap,h.live,?_,?_⟩
  all_goals first
    | simpa only [handed_owned_iff_taken] using h.kept
    | simpa only [handed_owned_iff_taken] using h.unique

/-- 实际共享堆调用的一次返回。供跨帧归纳复用，不要求调用者预先证明输出名字有界。 -/
theorem leave_resume (ha : Within a)
    (cross : (outputs.isSome || output.isSome || args.any (·.1.heap)) = true)
    (ok : leave a b args output target outputs = .ok out) :
    ∃ f ps hs, a.width ≤ f.width ∧ (∀ i, f.width ≤ i → f.env i = none) ∧
      f.exec = b.exec ∧ (∀ s, s ∈ hs ↔ Handed a args s) ∧ resume a b f ps hs = .ok out := by
  obtain ⟨f,ps,⟨wide,names,exec⟩,pass⟩ := prepare ha cross ok
  exact ⟨f,ps,_,wide,names,exec,fun s => by simp [collected],pass⟩

/-- 共享堆调用的两帧有界且 leave 成功时，所有形参和结果列均受归还检查。
    未激活名字可以超出调用帧的原宽度，收到活槽时才计入扫描范围。 -/
theorem leave_handoff (ha : Within a) (hb : Within b)
    (cross : (outputs.isSome || output.isSome || args.any (·.1.heap)) = true)
    (ok : leave a b args output target outputs = .ok out) : Handoff a b out args := by
  obtain ⟨f,ps,hs,wide,names,_,hand,pass⟩ := leave_resume ha cross ok
  obtain ⟨heap,env,_⟩ := resume_state (f := f) hb (fun i h => names i (by omega)) pass
  have bal := resume_balanced pass
  have inside (i s : Nat) (hit : f.env i = some s) : i < max f.width b.width := by
    apply Nat.lt_of_not_ge
    intro big
    rw [names i (by omega)] at hit
    contradiction
  refine ⟨heap,?_,?_,?_⟩ <;> simp only [env,heap]
  · intro i s hit
    exact (bal.names i (inside i s hit)).live s hit
  · intro s live keep
    have lt : s < max f.width b.width := by
      apply Nat.lt_of_not_ge
      intro big
      rw [ha.data s (by omega)] at live
      contradiction
    exact (bal.names s lt).kept live (by simpa [hand] using keep)
  · intro s live req
    have lt : s < max f.width b.width := by
      apply Nat.lt_of_not_ge
      intro big
      rw [hb.data s (by omega)] at live
      contradiction
    obtain ⟨i,_,hit,only⟩ := bal.returned s lt live (by simpa [MustReturn,hand] using req)
    exact ⟨i,hit,fun j eq => only j (inside j s eq) eq⟩

end Return
end Accord.Run
