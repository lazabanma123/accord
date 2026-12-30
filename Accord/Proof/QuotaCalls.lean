import Accord.Proof.QuotaLocal
import Accord.Proof.SafetyStep

/-! 共享堆的调用沿用同一份物理堆和默认堆。独立调用则要证明
    被调者以空堆进入、空堆离开，再把原样恢复的余额带回暂停的调用帧。 -/
namespace Accord.Run.Safety
open Acceptance Entry Physical Quota

variable {program : Executable} {trace : Bool} {fuel : Nat} {limit : Option Nat}
    {p : Procedure} {root f g : Frame} {d : Nat} {op : Op}

def Restores (program : Executable) (trace : Bool) (fuel : Nat) (limit : Option Nat) (d : Nat) :=
  ∀ ⦃q start done⦄, Entered program trace fuel limit d q start →
    executeCode program.code.items d q.code start = .ok done → Balance start done

private theorem loaded {caller n name args} (load : Route.Loaded f caller n name args) :
    caller = {f with stack := caller.stack} := by
  obtain ⟨_,_,_,xs,one,_⟩ := load
  rw [popArgs_shape xs] at one
  rw [pop_shape one]

private theorem standalone {caller start done args n ix}
    (fill : Route.spread caller args n = .ok (start,ix))
    (clean : Cleared done) (bal : Balance start done) :
    done.exec.remaining = caller.exec.remaining := by
  rw [Route.spread_shape fill] at bal
  exact bal.empty rfl (fun _ => rfl) rfl (clean.names 0) clean.data clean.trees

private theorem independent {caller child done landed args b label}
    (mix : MixedInputs f child args b) (separate : ¬b)
    (rest : caller = {f with stack := caller.stack})
    (ret : Return.Returned caller done landed args b)
    (bal : Balance (stamp child label) done) :
    Balance f landed := by
  obtain ⟨same,clean⟩ := ret.isolated separate
  have pay := bal.empty (by simp [stamp,mix.root,separate])
    (fun _ => by simp [stamp,mix.heap,separate]) (by simp [stamp,mix.trees,separate])
    (clean.names 0) clean.data clean.trees
  rw [rest] at same
  exact .same (by rw [same.env]) (by rw [same.heap]) same.trees (by
    rw [ret.exec,pay]; simp [stamp,mix.exec])

theorem Entered.step_balance (entered : Entered program trace fuel limit d p root)
    (children : Restores program trace fuel limit (d+1))
    (here : Before program.code.items d p.code root op f)
    (ok : step program.code.items d f op = .ok g) : Balance f g := by
  have h := entered.checked
  obtain ⟨_,_,_,_,_,replay⟩ := entered.replay here
  have reserved := replay.path.allOps (program.safety.roots _ h.verified.member) op (by simp)
  have bound := replay.before.tracked
  obtain ⟨site,_,_,_,facts,agg⟩ := replay.succeeded g ok
  have post := (completed bound site.route ok).ifPost child_returns
  have route := site.route
  cases route with
  | basic plain =>
    exact ordinary_step bound plain reserved facts.effects (fun k => (agg k).transfer) ok
  | refused _ reject => unfold step at ok; rw [reject] at ok; contradiction
  | partialApp _ _ caller load save =>
    unfold step at ok; rw [save] at ok
    cases ok
    rw [loaded load]
    exact .same rfl rfl rfl rfl
  | @apply _ _ q name caller start pick _ read _ call _ handoff =>
    obtain ⟨args,ix,load,len,fill⟩ := read
    unfold step at ok; rw [call] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    obtain ⟨clean,same⟩ := handoff done g ran res
    have bal := children (.applied entered here load pick len fill call) ran
    have paid := standalone fill clean bal
    obtain ⟨_,_,eq⟩ := bind_ok res
    cases eq
    exact local_frame same (paid.trans (by rw [loaded load]))
  | @invoke args outputs t target slots q caller child pick _ modes entry mix call proof handoff =>
    unfold step at ok; rw [call] at ok
    obtain ⟨done,ran,res⟩ := bind_ok ok
    obtain ⟨landed,pass,rfl,ret⟩ := handoff done g ran res
    have bal := children (.direct entered here pick entry call) ran
    have rest := (enter_mixed entry).1
    refine Balance.trans (g := landed) ?_ (.same rfl rfl rfl rfl)
    by_cases yes : Cross q args outputs
    case neg => exact independent mix yes rest ret bal
    have rootHere := Access.root_present entry yes
    have first : Balance f (stamp child s!"Call {q.name}") := by
      refine .same ?_ ?_ ?_ ?_ <;> simp [stamp,rootHere,mix.root,yes,mix.heap,mix.exec,mix.trees]
    obtain ⟨send,valid⟩ := child_returns proof ran
    rw [←modes] at send valid
    rw [rest] at pass
    have limits : Within {f with stack := caller.stack} := ⟨bound.names,bound.data,bound.epochs⟩
    have rootThere := (Access.writeback limits send valid pass).2 yes
    have rootBack : landed.env 0 = some 0 := post.heap true (fun _ => rootHere) reserved
    have keep := ret.shared yes
    exact (first.trans bal).trans (.same (rootBack.trans rootThere.symm)
      (by rw [keep.heap]) keep.treeTable (by rw [ret.exec]))

end Accord.Run.Safety
