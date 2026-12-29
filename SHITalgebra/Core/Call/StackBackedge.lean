import SHITalgebra.Core.Call.StackRounds

/-! 混合借用的严格回边检查。每次调用结束后，只有移交的所有权叶子和返回名
可能改变调用者的绑定。按这些名字比较帧，另行比较有序独占链。 -/
namespace SHITalgebra.Owner.StackBackedge
open Borrow (Loans)
open StackSeries (State Site Trace)
open StackRounds (Round)
open Structured (Code)

def siteNames (p : Site) : List Name := p.ret :: Aggregate.leaves p.arg

def roundNames (r : Round) : List Name :=
  r.shared.flatMap siteNames ++ r.exclusive.flatMap siteNames

def candidates (rs : List Round) : List Name := (rs.flatMap roundNames).eraseDups

variable {base : Loans} {x z : Name} {a b : State} {rs : List Round}
  {cs : List Code} {h : Heap} {s : Slot} {ops : List Instr} {full : Bool}

-- 两种借用模式共用同一个调用出口契约。局部名字即使在分支内出现也已清理。
private theorem series_outside {chain : StackSeries.Chain} {ps : List Site}
    (ok : StackSeries.checkWith chain base x a ps = some (b,cs))
    (away : z ∉ ps.flatMap siteNames) : b.frame.env z = a.frame.env z := by
  induction ps generalizing a cs with
  | nil => cases ok; rfl
  | cons p ps ih =>
    obtain ⟨⟨mid,c⟩,pass,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨last,ds⟩,suffix,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [List.flatMap_cons,List.mem_append,siteNames,List.mem_cons,not_or] at away
    obtain ⟨_,_,_,_,_,_,linked⟩ := StackSeries.checkedWith pass
    obtain ⟨_,_,_,called⟩ := StackLoan.resolved linked
    obtain ⟨_,_,⟨_,only⟩,_⟩ := StackCall.linked called
    rw [ih suffix away.2,only z away.1.1]
    simp [StackCall.retained,away.1.2]

theorem outside (ok : StackRounds.check base x a rs = some (b,cs))
    (away : z ∉ candidates rs) : b.frame.env z = a.frame.env z := by
  induction rs generalizing a cs with
  | nil => cases ok; rfl
  | cons r rs ih =>
    obtain ⟨⟨mid,us⟩,pass,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨last,vs⟩,suffix,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [candidates,List.mem_eraseDups,List.flatMap_cons,roundNames,
      List.mem_append,not_or] at away
    obtain ⟨_,_,_,_,_,_,_,_,first,_,second,_⟩ := StackMixed.linked pass
    rw [ih suffix (by simpa only [candidates,List.mem_eraseDups] using away.2)]
    have left := series_outside first away.1.1
    have right := series_outside second away.1.2
    exact right.trans left

-- 差异列表用于解释被拒绝的回边。入口和出口的函数式环境无需全域判等。
def changed (a b : State) (rs : List Round) : List Name :=
  (candidates rs).filter fun z => a.frame.env z != b.frame.env z

theorem changed_iff (ok : StackRounds.check base x a rs = some (b,cs)) :
    z ∈ changed a b rs ↔ a.frame.env z ≠ b.frame.env z := by
  simp only [changed,List.mem_filter,bne_iff_ne]
  constructor
  · exact And.right
  · intro diff
    by_cases mem : z ∈ candidates rs
    · exact ⟨mem,diff⟩
    · exact (diff (outside ok mem).symm).elim

def agrees (a b : State) (rs : List Round) : Bool :=
  a.names == b.names && (candidates rs).all fun z => a.frame.env z == b.frame.env z

theorem agrees_iff (ok : StackRounds.check base x a rs = some (b,cs)) :
    agrees a b rs = true ↔ b = a := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  constructor
  · rintro ⟨names,same⟩
    have frame : b.frame = a.frame := by
      apply Frame.same_frame
      · funext z
        by_cases mem : z ∈ candidates rs
        · exact (same z mem).symm
        · exact outside ok mem
      · simp
    exact (State.mk.injEq ..).mpr ⟨frame,names.symm⟩
  · rintro rfl
    exact ⟨rfl,fun _ _ => rfl⟩

-- 先检查每次调用，再决定生成的代码是否能在入口状态下重复。
def loop? (base : Loans) (x : Name) (a : State) (rs : List Round) : Option (List Code) := do
  let (b,cs) ← StackRounds.check base x a rs
  if agrees a b rs then some cs else none

theorem loop_iff : loop? base x a rs = some cs ↔
    StackRounds.check base x a rs = some (a,cs) := by
  constructor
  · intro ok
    obtain ⟨⟨b,ds⟩,pass,rest⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at rest
    split at rest
    · rename_i same
      cases (agrees_iff pass).mp same
      cases rest
      exact pass
    · contradiction
  · intro pass
    simp [loop?,pass,(agrees_iff pass).mpr rfl]

-- 调用本身合法时，所有拒绝都能给出一处绑定差异或独占链差异。
theorem rejected_iff (ok : StackRounds.check base x a rs = some (b,cs)) :
    loop? base x a rs = none ↔ a.names ≠ b.names ∨ ∃ z, z ∈ changed a b rs := by
  by_cases names : a.names = b.names <;> simp [loop?,ok,agrees,changed,names]

theorem repeatable (pass : loop? base x a rs = some cs) (n : Nat) :
    StackRounds.check base x a (List.replicate n rs).flatten =
      some (a,(List.replicate n cs).flatten) :=
  StackRounds.repeatable (loop_iff.mp pass) n

theorem sound (wf : NoFuture h) (entry : project h = a.frame.table)
    (bound : a.frame.env (base.root x) = some s)
    (pass : loop? base x a rs = some cs) (n : Nat)
    (seen : Trace (List.replicate n cs).flatten ops full) :
    ∃ e k, evalWith Heap.step a.frame.env h ops = some (e,k) ∧
      OwnOK e (project k) ∧ NoFuture k ∧ e (base.root x) = some s ∧
      k.epoch s = h.epoch s ∧
      (full = true → e = a.frame.env ∧ project k = a.frame.table) :=
  StackRounds.repeat_sound wf entry bound (loop_iff.mp pass) n seen

end SHITalgebra.Owner.StackBackedge
