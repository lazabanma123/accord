import Accord.Interpreter.Memory

/-! 普通整槽复制的执行与投影。实际槽由执行帧选择，静态槽号只作提示。
    Rc 的增持另有计数和溢出义务，这里只处理 retain = false。 -/
namespace Accord.Run
open SHITalgebra

variable {f : Frame} {p q : E.State} {src dst hint : Nat}

-- 运行时的读取经过解码，重新入堆时恢复同一份原始数据。
theorem encode_decode (n : Nat) : encode (decode n) = n := by
  unfold encode decode
  repeat' first | omega | split

-- 静态读取不改表。即使源未激活，投影仍检查源名存在。
private theorem duplicate_effects {fromLabel label : String}
    (step : p.advance (Op.duplicate src dst hint fromLabel label false).effects = some q) :
    p.advance [.read src] = some p ∧ p.advance [.create dst hint 0] = some q := by
  change p.advance ([.read src] ++ [.create dst hint 0]) = some q at step
  rw [Owner.Frame.advance_iff, Owner.eval_append] at step
  have read : p.advance [.read src] = some p := by
    cases hit : p.env src with
    | none => simp [Owner.evalWith,Owner.lower,Owner.resolve,hit] at step
    | some slot =>
      have live := (p.owns.cover slot).mpr ⟨src,hit⟩
      apply Owner.Frame.advance_iff.mpr
      simp [Owner.evalWith,Owner.lower,Owner.resolve,hit,execute,Table.step,Table.lookup,
        live,Table.applyAt]
  rw [Owner.Frame.advance_iff.mp read] at step
  exact ⟨read,Owner.Frame.advance_iff.mpr step⟩

theorem duplicate_vacant (fromLabel label : String) (rel : Matches f p)
    (step : p.advance (Op.duplicate src dst hint fromLabel label false).effects = some q)
    (vac : src ∈ f.vacant) :
    duplicate f src dst fromLabel label false = .ok {f with vacant := dst :: f.vacant} ∧
      Matches {f with vacant := dst :: f.vacant} q := by
  exact ⟨by simp [duplicate,vac]; rfl, (vacant_step rel (duplicate_effects step).2).2.2⟩

theorem duplicate_oom (fromLabel label : String) (rel : Matches f p)
    (step : p.advance (Op.duplicate src dst hint fromLabel label false).effects = some q)
    (active : src ∉ f.vacant) (ne : dst ≠ 0) (oom : f.exec.remaining = some 0) :
    duplicate f src dst fromLabel label false = .error s!"OOM: {label} 分配失败" := by
  obtain ⟨read,create⟩ := duplicate_effects step
  obtain ⟨_,_,_,_,mid,ok,matched,_,_,_,_,_,stk,quota,_⟩ := read_step fromLabel rel read active
  have new := (vacant_step matched create).1
  have failed := create_oom (s := freeSlot mid) label stk new ne (quota.trans oom)
  simp [duplicate,active,ok]
  exact failed

-- memory 的计数器达到阈值时可能执行 compact。两种情况下，未激活位置、
-- 在途任务、Rc 池与子树均不属于这次复制所改变的状态。
private def untouched (f : Frame) := (f.vacant,f.pending,f.exec.pool,f.trees)

private theorem read_untouched {s n : Nat} {label : String} {out : Frame}
    (source : f.env src = some s) (val : f.heap.data s = some n)
    (ok : memory f (.read src) label = .ok out) : untouched out = untouched f := by
  simp [memory,Owner.evalWith,Owner.lower,Owner.resolve,source,execute,Heap.step,
    Heap.lookup,val,Heap.applyAt] at ok
  split at ok <;> cases ok <;> rfl

private theorem create_untouched {s : Nat} {label : String} {out : Frame} {n : Int}
    {vs : List Value} (stk : f.stack = .scalar n :: vs) (vac : dst ∉ f.vacant)
    (unbound : f.env dst = none) (empty : f.heap.data s = none) (ne : dst ≠ 0)
    (room : f.exec.remaining ≠ some 0)
    (ok : memory f (.create dst s 0) label = .ok out) : untouched out = untouched f := by
  simp [memory,popInt,pop,stk,vac,unbound,empty,ne,room,Owner.evalWith,Owner.lower,
    Owner.resolve,execute,Heap.step] at ok
  split at ok <;> cases ok <;> rfl

-- 只有一个空位置变成活槽，且新旧两个名字仍各自拥有它们的值。
structure Duplicated (f out : Frame) (src dst s n : Nat) : Prop where
  source : f.env src = some s
  value : f.heap.data s = some n
  unbound : f.env dst = none
  fresh : f.heap.data (freeSlot f) = none
  distinct : s ≠ freeSlot f
  names : out.env = put f.env dst (some (freeSlot f))
  data : out.heap.data = put f.heap.data (freeSlot f) (some n)
  keptSource : out.env src = some s
  keptValue : out.heap.data s = some n
  stack : out.stack = f.stack
  quota : out.exec.remaining = f.exec.remaining.map (· - 1)
  released : out.released = f.released
  vacant : out.vacant = f.vacant
  pending : out.pending = f.pending
  pool : out.exec.pool = f.exec.pool
  trees : out.trees = f.trees

theorem duplicate_active (fromLabel label : String) (rel : Matches f p)
    (step : p.advance (Op.duplicate src dst hint fromLabel label false).effects = some q)
    (active : src ∉ f.vacant) (ne : dst ≠ 0) (room : f.exec.remaining ≠ some 0) :
    ∃ out s n, duplicate f src dst fromLabel label false = .ok out ∧
      Matches out q ∧ Duplicated f out src dst s n := by
  obtain ⟨read,create⟩ := duplicate_effects step
  obtain ⟨s,n,source,val,mid,ok,matched,env,heap,width,_,_,stk,quota,freed⟩ :=
    read_step fromLabel rel read active
  have empty := (first_free f (rel.data _ (Nat.le_refl _))).1
  have distinct : s ≠ freeSlot f := by
    intro eq
    rw [eq,empty] at val
    contradiction
  have slot : freeSlot mid = freeSlot f := by rw [freeSlot_eq,freeSlot_eq f,width,heap]
  have enough : mid.exec.remaining ≠ some 0 := by rw [quota]; exact room
  obtain ⟨out,done,after,names,data,left,stack,release⟩ :=
    fresh label matched create ne stk enough
  obtain ⟨vac,unbound,_⟩ := vacant_step matched create
  have different : src ≠ dst := by
    intro eq
    rw [env,← eq,source] at unbound
    contradiction
  have kept := (create_untouched stk vac unbound (by rw [slot,heap]; exact empty)
    ne enough done).trans (read_untouched source val ok)
  simp only [untouched,Prod.mk.injEq] at kept
  obtain ⟨vacant,pending,pool,trees⟩ := kept
  refine ⟨out,s,n,?_,after,source,val,env ▸ unbound,empty,distinct,?_,?_,?_,?_,stack,?_,
    release.trans freed,vacant,pending,pool,trees⟩
  · simp [duplicate,active,ok]
    exact done
  · rw [names,env,slot]
  · rw [data,heap,slot,encode_decode]
  · simp [names,env,put,different,source]
  · simp [data,heap,slot,put,distinct,val]
  · rw [left,quota]

end Accord.Run
