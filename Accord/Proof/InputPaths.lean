import Accord.Proof.ExecutionPath

/-! 沿静态路径回放调用准备状态。分支仅继承两臂都能提供的名字。
    每次回到循环头都至少保有初始信息，不要求循环执行或退出。 -/
namespace Accord.FrameInputs

private structure Ext (s t : State) : Prop where
  heap : s.heap → t.heap
  vars : ∀ ⦃i⦄, i ∈ s.vars → i ∈ t.vars

variable {s t u v : State} {xs ys : List Op} {x : Op} {k : Bool}

private theorem Ext.refl (s : State) : Ext s s := ⟨id,fun _ h => h⟩

private theorem Ext.trans (h : Ext s t) (j : Ext t u) : Ext s u :=
  ⟨fun a => j.heap (h.heap a),fun _ a => j.vars (h.vars a)⟩

private theorem Ext.pack (h : Ext s t) {fields} (ok : packable s fields) :
    packable t fields := by
  apply List.all_eq_true.mpr
  rintro ⟨i,ty⟩ member
  have val := List.all_eq_true.mp ok _ member
  dsimp only at val ⊢
  split at val <;> rename_i which <;> simp [which] at val ⊢
  · exact h.heap val
  exact h.vars val

private theorem Ext.check (h : Ext s t) (ok : require s x) : require t x := by
  cases x <;> try rfl
  case «seal» => exact h.pack ok
  case elements op _ => cases op <;> first | rfl | exact h.pack ok
  case gather =>
    simp only [require,List.all_eq_true] at ok ⊢
    exact fun i m => Std.HashSet.contains_iff_mem.mpr (h.vars (Std.HashSet.contains_iff_mem.mp (ok i m)))
  case invoke =>
    simp only [require,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true] at ok ⊢
    refine ⟨ok.1.imp_right h.heap,?_⟩
    rintro ⟨m,i⟩ mem
    exact (ok.2 _ mem).imp_right (fun hit => Std.HashSet.contains_iff_mem.mpr
      (h.vars (Std.HashSet.contains_iff_mem.mp hit)))

private theorem Ext.step (h : Ext s t) : Ext (advance s x) (advance t x) := by
  constructor
  · simp only [advance,root]
    split
    · exact id
    simp only [Bool.and_eq_true]
    exact fun p => ⟨h.heap p.1,p.2⟩
  · intro i
    simp only [advance,Std.HashSet.mem_insertMany_list]
    exact fun a => a.imp_left (fun q => h.vars q)

private theorem monotone (ok : block s xs = some t) (h : Ext s u) :
    ∃ v, block u xs = some v ∧ Ext t v := by
  induction xs generalizing s u with
  | nil => cases ok; exact ⟨u,rfl,h⟩
  | cons x xs ih =>
    simp only [block] at ok ⊢
    split at ok
    · rename_i yes
      rw [ite_eq_left (h.check yes)]
      exact ih ok h.step
    contradiction

private theorem stays (ok : block s xs = some t) {i} (mem : i ∈ s.vars) : i ∈ t.vars := by
  induction xs generalizing s with
  | nil => cases ok; exact mem
  | cons x xs ih =>
    rw [block] at ok
    split at ok
    · exact ih ok (Std.HashSet.mem_insertMany_list.mpr (.inl mem))
    contradiction

private theorem append (s : State) (xs ys : List Op) :
    block s (xs ++ ys) = (block s xs).bind fun t => block t ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,block]; split <;> first | exact ih _ | rfl

private def Post (k : Bool) (r : Option State) (d : Option Exit) (v : State) : Prop :=
  match d with
  | none => ∃ t, r = some t ∧ Ext t v
  | some .returned => True
  | some .again | some .stop => k → v.heap

private theorem mergeSide {a b : Out} {r} (ok : merge a b = some r ∨ merge b a = some r) :
    ∃ ta, a = some ta ∧ ∀ t, ta = some t → ∃ u, r = some u ∧ Ext u t := by
  rcases a with _|(_|a) <;> rcases b with _|(_|b) <;> simp [merge] at ok
  · subst r; exact ⟨none,rfl,by simp⟩
  · subst r; exact ⟨none,rfl,by simp⟩
  · subst r; exact ⟨some a,rfl,by rintro t h; cases h; exact ⟨_,rfl,.refl _⟩⟩
  · refine ⟨some a,rfl,?_⟩
    rintro t eq
    cases eq
    rcases ok with eq|eq <;> subst r <;> refine ⟨_,rfl,⟨?_,?_⟩⟩
    all_goals
      first
      | intro h; exact (Bool.and_eq_true_iff.mp h).1
      | intro h; exact (Bool.and_eq_true_iff.mp h).2
      | intro i h
        have both := Std.HashSet.mem_inter_iff.mp (Std.HashSet.contains_iff_mem.mpr h)
        exact Std.HashSet.contains_iff_mem.mp (by first | exact both.1 | exact both.2)

private theorem loopFacts {test body r}
    (ok : scan s k (.loop test body) = some r) :
    r = some s ∧ ∃ t u, block s test = some t ∧ scan t s.heap body = some u ∧
      (s.heap → t.heap ∧ ∀ v, u = some v → v.heap = true) := by
  rw [scan] at ok
  cases testOk : block s test with
  | none => simp [testOk] at ok
  | some t =>
    cases next : scan t s.heap body with
    | none => simp [testOk,next] at ok
    | some u =>
      simp only [testOk,next,Bind.bind,Option.bind] at ok
      split at ok
      · contradiction
      rename_i yes
      cases ok
      refine ⟨rfl,t,u,rfl,next,?_⟩
      intro base
      simp [base] at yes
      refine ⟨yes.1,?_⟩
      rintro v rfl
      exact yes.2

private theorem Post.stronger {r d} (h : Post k r d s) (more : Ext s t) :
    Post k r d t := by
  cases d with
  | none =>
    obtain ⟨u,eq,le⟩ := h
    exact ⟨u,eq,le.trans more⟩
  | some e =>
    cases e <;> simp only [Post] at h ⊢
    all_goals first | trivial | exact fun base => more.heap (h base)

private theorem branch {a b r d}
    (ok : merge (scan s k a) b = some r ∨ merge b (scan s k a) = some r)
    (ih : ∀ {j}, scan s k a = some j → ∃ v, block s xs = some v ∧ Post k j d v) :
    ∃ v, block s xs = some v ∧ Post k r d v := by
  obtain ⟨j,side,common⟩ := mergeSide ok
  obtain ⟨v,first,post⟩ := ih side
  refine ⟨v,first,?_⟩
  cases d with
  | none =>
    obtain ⟨t,eq,ext⟩ := post
    obtain ⟨u,hit,le⟩ := common _ eq
    exact ⟨u,hit,le.trans ext⟩
  | some e => cases e <;> exact post

private theorem path {p d r} (walk : ExecutionPath p xs d)
    (ok : scan s k p = some r) : ∃ v, block s xs = some v ∧ Post k r d v := by
  induction walk generalizing s k r with
  | block =>
    simp only [scan,Option.map_eq_some_iff] at ok
    obtain ⟨v,done,rfl⟩ := ok
    exact ⟨v,done,v,rfl,.refl _⟩
  | @exit d =>
    refine ⟨s,rfl,?_⟩
    cases d <;> simp [Post,scan] at *
    all_goals exact ok.1
  | @next a _ b _ d _ _ left right =>
    rw [scan] at ok
    cases l : scan s k a with
    | none => simp [l] at ok
    | some j =>
      obtain ⟨v,first,t,rfl,more⟩ := left l
      simp only [l] at ok
      obtain ⟨z,last,post⟩ := right ok
      obtain ⟨u,tail,ext⟩ := monotone last more
      exact ⟨u,by rw [append,first]; exact tail,post.stronger ext⟩
  | @skip a _ d b _ ih =>
    rw [scan] at ok
    cases l : scan s k a with
    | none => simp [l] at ok
    | some j =>
      obtain ⟨v,first,post⟩ := ih l
      refine ⟨v,first,?_⟩
      cases d <;> exact post
  | left _ ih => rw [scan] at ok; exact branch (.inl ok) (fun h => ih h)
  | right _ ih => rw [scan] at ok; exact branch (.inr ok) (fun h => ih h)
  | done =>
    obtain ⟨rfl,t,_,test,_,keep⟩ := loopFacts ok
    exact ⟨t,test,s,rfl,⟨fun h => (keep h).1, fun _ m => stays test m⟩⟩
  | stop _ ih =>
    obtain ⟨rfl,t,_,test,body,_⟩ := loopFacts ok
    obtain ⟨v,run,base⟩ := ih body
    exact ⟨v,by rw [append,test]; exact run,s,rfl,⟨base,fun _ m => stays run (stays test m)⟩⟩
  | ret _ ih =>
    obtain ⟨_,t,_,test,body,_⟩ := loopFacts ok
    obtain ⟨v,run,_⟩ := ih body
    exact ⟨v,by rw [append,test]; exact run, trivial⟩
  | @again d b _ test _ out dest _ _ ih more =>
    obtain ⟨rfl,t,j,hit,body,keep⟩ := loopFacts ok
    obtain ⟨v,run,post⟩ := ih body
    have back : Ext s v := by
      refine ⟨?_,fun _ m => stays run (stays hit m)⟩
      rcases dest with rfl | rfl
      · obtain ⟨u,eq,le⟩ := post
        exact fun h => le.heap ((keep h).2 u eq)
      exact post
    obtain ⟨z,tail,last⟩ := more ok
    obtain ⟨w,later,strong⟩ := monotone tail back
    exact ⟨w,by rw [append,append,hit,Option.bind_some,run]; exact later,last.stronger strong⟩

/-- 在将要执行的位置核对前提。不会把尚未成功的 op 对帧的影响计入它的输入。 -/
theorem before {ps p} (check : check ps p)
    (pre : ExecutionPrefix p.code (xs ++ [x])) :
    ∃ u, block (initial ps p) xs = some u ∧ require u x := by
  obtain ⟨tail,d,full⟩ := pre.extend
  obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp check
  obtain ⟨v,done,_⟩ := path full hit
  rw [List.append_assoc,append] at done
  cases ready : block (initial ps p) xs with
  | none => simp [ready] at done
  | some u =>
    refine ⟨u,rfl,?_⟩
    cases h : require u x
    · simp [ready,block,h] at done
    · rfl
/-- 正常完成的过程也要检查最后一个 gather，不需要在其后虚构调用点。 -/
theorem complete {ps p d} (check : check ps p) (done : ExecutionPath p.code xs d) :
    ∃ u, block (initial ps p) xs = some u := by
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp check
  obtain ⟨u,pass,_⟩ := path done ok
  exact ⟨u,pass⟩

end Accord.FrameInputs
