import Accord.Proof.OperandSafetyInvoke
import Accord.Proof.OperandSafetyApply

/-! 字段条件沿真实值传播。pack 才需要检查栈中对应元素，另两种记录构造
    （存储解码和溢出结果）在 Origin 中已证明全部为标量。 -/
namespace Accord.Run.Entry.Operand.Call
open Accord.OperandSafety.Calls Physical Acceptance

variable {ps : Array Procedure} {t : Table} {s : Row} {f g : Frame}
  {p : Procedure} {d : Nat} {sub : ChildProof} {op : Op}

def Fields (t : Table) (s : Row) (op : Op) :=
  ∀ i ∈ t.fields, protects i (s,op)

private theorem block_mem {c : Row} {xs : List Op} (mem : (s,op) ∈ (block ps t c xs).sites) :
    op ∈ xs := by
  induction xs generalizing c with
  | nil => simp [block] at mem
  | cons head rest ih =>
    rw [block] at mem
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq; exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih tail)

private theorem allOps {c : Code} {u : Row} {ok : Op → Bool}
    (all : c.allOps ok) (mem : (s,op) ∈ (scan ps t u c).sites) : ok op := by
  induction c generalizing u with
  | exit => simp [scan] at mem
  | block => exact List.all_eq_true.mp all op (block_mem mem)
  | seq a b l r | branch a b l r =>
    rw [scan] at mem
    rcases List.mem_append.mp mem with first | last
    · exact l (Bool.and_eq_true_iff.mp all).1 first
    exact r (Bool.and_eq_true_iff.mp all).2 last
  | loop test body ih =>
    rw [scan] at mem
    rcases List.mem_append.mp mem with first | last
    · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).1 _ (block_mem first)
    exact ih (Bool.and_eq_true_iff.mp all).2 last

theorem listed (member : p ∈ ps) (mem : (s,op) ∈ sites ps t p) : Origin.Listed ps op := by
  intro name avoided
  refine ⟨p,member,?_⟩
  cases eq : p.code.allOps (Origin.avoids name) with
  | false => rfl
  | true => rw [allOps eq mem] at avoided; contradiction

private theorem assembled {n vs rest} (fit : Matches ps t s f)
    (known : Fields t s (.pack n)) (pop : popArgs f n = .ok (vs,rest)) :
    Origin.Policy.scalars ⟨ps,fun i => i ∈ t.fields⟩ vs.toArray := by
  intro i v index pos
  have obs : vs[i]? = some v := by simpa using pos
  obtain ⟨stk,len⟩ := Active.stack_order pop
  have lt : i < vs.length := (List.getElem?_eq_some_iff.mp obs).choose
  subst n
  have mark := known i index
  simp only [protects,lt,↓reduceIte,beq_iff_eq] at mark
  obtain ⟨w,hit,k,rfl⟩ := fit.stack mark (by decide)
  rw [stk,List.getElem?_append_left (by simp; omega),List.getElem?_reverse (by omega)] at hit
  rw [show vs.length - 1 - (vs.length - 1 - i) = i by omega,obs] at hit
  exact ⟨k,Option.some.inj hit⟩

theorem preserve (offer : Offers ps t d sub) (raw : Raw ps t f) (fit : Matches ps t s f)
    (whereAt : Origin.Listed ps op) (fields : Fields t s op) (good : ValidSite ps t s op)
    (r : Route ps d sub f op) (ok : step ps d f op = .ok g) : Raw ps t g := by
  unfold step at ok
  cases r with
  | basic plain =>
    refine Origin.Sourced.basic_with raw whereAt plain ?_ ok
    rintro n vs rest rfl pop
    exact assembled fit fields pop
  | refused _ reject => rw [reject] at ok; contradiction
  | partialApp _ _ _ load save =>
    rw [save] at ok
    cases ok
    obtain ⟨src,args,caller⟩ := Origin.Sourced.loaded raw load
    exact caller.pushed (.closure src args)
  | @invoke _ _ _ _ _ proc _ _ picked _ _ entered _ call proof handoff =>
    rw [call] at ok
    obtain ⟨done,ran,out⟩ := bind_ok ok
    obtain ⟨landed,back,rfl,_⟩ := handoff _ _ ran out
    have input := direct fit good picked entered s!"Call {proc.name}"
    have h := offer proof input (.direct entered _) (raw.direct entered _) ran
    exact ((Origin.Sourced.entered raw entered).1.returned h.raw back).same rfl rfl rfl rfl
  | apply picked _ read _ call proof _ =>
    obtain ⟨args,ix,loaded,arity,filled⟩ := read
    rw [call] at ok
    obtain ⟨done,ran,out⟩ := bind_ok ok
    obtain ⟨_,fin,eq⟩ := bind_ok out
    cases eq
    have input := indirect raw fit good picked loaded arity filled
    have h := offer proof input (.closure filled) (raw.closure loaded filled) ran
    have caller := (Origin.Sourced.loaded raw loaded).2.2
    exact ⟨caller.stack.cons (Origin.Sourced.finished h.raw fin),caller.vars,caller.result,caller.trees⟩

end Accord.Run.Entry.Operand.Call
