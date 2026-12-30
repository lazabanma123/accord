import Accord.Proof.MixedEntry
import Accord.Proof.FrameStorage

/-! 共享堆调用与纯值调用的两种返回。前者逐槽交接，后者独立建堆，
    因而必须在返回前把被调帧彻底清空。 -/
namespace Accord.Run
open Physical
namespace Return

variable {a b out : Frame} {args : List Input.Arg}
    {output target : Option Nat} {outputs : Option (List (Nat × Ty))}

structure Local (a out : Frame) : Prop where
  env : out.env = a.env
  heap : out.heap = a.heap
  trees : out.trees = a.trees
  width : out.width = a.width
  released : out.released = a.released
  tasks : out.pending = a.pending
  inactive : out.vacant = a.vacant

theorem local_leave (hb : Within b) (plain : args.any (·.1.heap) = false)
    (ok : leave a b args none target none = .ok out) :
    Local a out ∧ out.exec = b.exec ∧ Cleared b := by
  cases layout : b.bundle
  case some => simp only [leave,layout,ResultPorts.compatible] at ok; contradiction
  simp only [leave,layout,ResultPorts.compatible,↓reduceIte,plain,
    Option.isSome_none,Bool.false_or,Bool.not_false] at ok
  obtain ⟨u,one,rest⟩ := Physical.bind_ok ok
  have keep := fold_ok (fun z : Frame × List Nat × List Nat × List Nat × Std.Legacy.Range =>
      Local a z.1 ∧ z.1.exec = b.exec) ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩ one (by
    rintro ⟨m,x⟩ mem p hp t hit
    have scalar : ¬m.heap := by
      intro heap
      have : args.any (·.1.heap) := List.any_eq_true.mpr ⟨(m,x),mem,heap⟩
      simp [plain] at this
    simp only [scalar,Bool.false_eq_true,↓reduceIte] at hit
    obtain ⟨⟨env,heap,trees,width,slots,tasks,vac⟩,host⟩ := hp
    repeat' first | contradiction | split at hit
    all_goals cases hit; exact ⟨⟨env,heap,trees,width,slots,tasks,vac⟩,host⟩)
  clear ok one
  simp only [Option.getD_none,List.forIn_nil,pure_bind] at rest
  split at rest
  all_goals try contradiction
  obtain ⟨_,fin,eq⟩ := Physical.bind_ok rest
  cases eq
  obtain ⟨⟨env,heap,trees,width,slots,tasks,vac⟩,host⟩ := keep
  exact ⟨⟨env,heap,trees,width,slots,tasks,vac⟩,host,finish_cleared hb fin⟩

/-- 地址、载荷都相同还不够。未交出的活对象不会在子调用期间被释放再创建。 -/
structure Shared (a b out : Frame) (args : List Input.Arg) : Prop extends Handoff a b out args where
  treeTable : out.trees = b.trees
  tasks : out.pending = b.pending
  stable : ∀ s, (a.heap.data s).isSome → ¬ Handed a args s →
    out.heap.epoch s = a.heap.epoch s

structure Returned (a b out : Frame) (args : List Input.Arg) (cross : Bool) : Prop where
  exec : out.exec = b.exec
  shared : cross → Shared a b out args
  isolated : ¬cross → Local a out ∧ Cleared b

theorem returned {root start : Frame}
    (ha : Tracked root a) (hb : Tracked start b)
    (heap : (outputs.isSome || output.isSome || args.any (·.1.heap)) → start.heap = a.heap)
    (ok : leave a b args output target outputs = .ok out) :
    Tracked root out ∧ Returned a b out args (outputs.isSome || output.isSome || args.any (·.1.heap)) := by
  by_cases cross : (outputs.isSome || output.isSome || args.any (·.1.heap)) = true
  · obtain ⟨f,ps,hs,_,names,exec,_,pass⟩ := leave_resume ha.toWithin cross ok
    have bound (i) (hi : max f.width b.width ≤ i) := names i (by omega)
    obtain ⟨data,env,tasks,_,_,width,_⟩ := resume_state hb.toWithin bound pass
    obtain ⟨host,trees⟩ := resume_payload pass
    have run := host.trans exec
    have records : Records a b := by
      constructor
      · rw [←heap cross]; exact hb.mono
      · intro i; rw [←heap cross]; exact hb.kept i
    have hand := leave_handoff ha.toWithin hb.toWithin cross ok
    refine ⟨⟨?_,ha.toRecords.resume_keeps records hb.toWithin bound pass,
      by rw [run,hb.runtime],by rw [data,trees]; exact hb.attached⟩,run,fun _ => ⟨hand,trees,tasks,?_⟩,fun no => False.elim (no cross)⟩
    · constructor <;> intro i hi <;> rw [width] at hi
      · rw [env]; exact bound i hi
      · rw [data]; exact hb.data i (by omega)
      · rw [data]; exact hb.epochs i (by omega)
    · intro s live old
      rw [data]
      exact (records.kept s).mp (hand.kept s live old).2
  · cases outputs <;> cases output <;> simp at cross
    have no : args.any (·.1.heap) = false := by simpa using cross
    obtain ⟨keep,run,done⟩ := local_leave hb.toWithin no ok
    refine ⟨ha.same keep.env keep.heap keep.width keep.released ?_ keep.trees,run,?_,fun _ => ⟨keep,done⟩⟩
    · rw [run,hb.runtime,ha.runtime]
    · simp only [no,Option.isSome_none,Bool.false_or,Bool.false_eq_true,false_implies]

end Return
end Accord.Run