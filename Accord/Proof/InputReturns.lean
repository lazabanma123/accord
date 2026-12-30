import Accord.Proof.InputLocal
import Accord.Proof.TypeEquality

/-! 成功归还保留调用者的普通变量，补齐所有普通结果列。只有没有目标、
    没有结果列的调用向值栈压入一个结果。这里直接分解 leave 和 resume。 -/
namespace Accord.Run.Entry
open Physical FrameInputs

variable {a b f g : Frame} {args : List Input.Arg}
    {output target : Option Nat} {outputs : Option (List (Nat × Ty))}

def updates (args : List Input.Arg) :=
  args.filterMap fun (m,x) => if m == .update then some x else none

private def Columns (f g : Frame) (xs : ReturnCheck.Fields) :=
  Delivered f g (columns xs) ∧ Changes f g (columns xs) (ResultPorts.owners xs)

private abbrev Cols := Frame × List Nat × List Nat × List (Nat × Ty)

private theorem deliverFields {xs : List (Nat × Ty)} {k : Nat × Ty → Cols → Check (ForInStep Cols)}
    {p r : Cols} (ok : forIn xs p k = .ok r) (same : ResultPorts.sameTypes xs p.2.2.2)
    (next : ∀ src ty (u : Cols) dst tail t,
      Std.Stream.next? u.2.2.2 = some ((dst,ty),tail) → k (src,ty) u = .ok t →
      ∃ v : Cols, t = .yield v ∧ v.2.2.2 = tail ∧ Columns u.1 v.1 [(dst,ty)]) :
    Columns p.1 r.1 p.2.2.2 := by
  induction xs generalizing p with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    simp [ResultPorts.sameTypes] at same
    rw [same]
    exact ⟨.same rfl rfl rfl,.same rfl rfl⟩
  | cons hd xs ih =>
    obtain ⟨src,ty⟩ := hd
    rw [List.forIn_cons] at ok
    obtain ⟨t,one,rest⟩ := bind_ok ok
    cases e : p.2.2.2 with
    | nil => simp [ResultPorts.sameTypes,e] at same
    | cons field ys =>
      obtain ⟨dst,other⟩ := field
      simp only [ResultPorts.sameTypes,Ty.beq_list_iff,e,List.map_cons,List.cons.injEq] at same
      obtain ⟨rfl,eq⟩ := same
      have first : Std.Stream.next? p.2.2.2 = some ((dst,ty),ys) := by rw [e]; rfl
      obtain ⟨v,rfl,stream,after⟩ := next src ty p _ _ _ first one
      have tail := ih (p := v) rest (by rw [stream,ResultPorts.sameTypes,Ty.beq_list_iff]; exact eq)
      rw [stream] at tail
      unfold Columns
      rw [← show columns [(dst,ty)] ++ columns ys = columns ((dst,ty)::ys) by
        unfold columns; exact (List.filterMap_append ..).symm,
        ← show ResultPorts.owners [(dst,ty)] ++ ResultPorts.owners ys =
          ResultPorts.owners ((dst,ty)::ys) by
            unfold ResultPorts.owners; exact (List.filterMap_append ..).symm]
      exact ⟨after.1.trans tail.1,after.2.trans tail.2⟩

private theorem resumed {ports handed} (ok : resume a b f ports handed = .ok g) :
    g.vars = f.vars ∧ g.stack = f.stack ∧ g.result = f.result ∧ g.vacant = f.vacant := by
  unfold resume at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  obtain ⟨⟨⟩,_,last⟩ := bind_ok rest
  cases last
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem leave_values (ok : leave a b args output target outputs = .ok g) :
    (∀ ⦃i⦄, i ∈ a.vars ∨ i ∈ columns (outputs.getD []) → i ∈ g.vars) ∧
    g.result = a.result ∧
    g.stack.length = a.stack.length + (if output.isSome || outputs.isSome then 0 else 1) ∧
    Changes a g (updates args ++ columns (outputs.getD []))
      (Activation.returned args ++ ResultPorts.owners (outputs.getD [])) := by
  by_cases layout : ResultPorts.compatible b.bundle outputs = true
  case neg => simp only [leave,layout] at ok; contradiction
  simp only [leave,layout,↓reduceIte] at ok
  obtain ⟨u,one,rest⟩ := bind_ok ok
  have params := fold_ok (fun z : Frame × List Nat × List Nat × List Nat × Std.Legacy.Range =>
    Delivered a z.1 [] ∧ Changes a z.1 (updates args) (Activation.returned args))
    ⟨.same rfl rfl rfl,.same rfl rfl⟩ one (by
      rintro ⟨mode,id⟩ mem p ⟨hp,hc⟩ t hit
      clear ok rest one
      dsimp only at hit
      cases mode <;> simp (config := {ground := true}) only [Passing.heap,Passing.exclusive,
        Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] at hit
      all_goals repeat' first | contradiction | split at hit
      all_goals
        cases hit
        refine ⟨⟨?_,hp.stack,hp.result⟩,?_,?_⟩
        · intro i m
          first | exact hp.vars m | exact Std.HashMap.mem_insert.mpr (.inr (hp.vars m))
        · first
          | exact hc.stable
          | intro i ne
            have away : id ≠ i := fun e =>
              ne (List.mem_filterMap.mpr ⟨_,mem,by simp (config := {ground := true}) [e]⟩)
            simp [Std.HashMap.getElem?_insert,away,hc.stable ne]
        · first
          | exact hc.vacant
          | exact fun _ m => hc.vacant (List.mem_of_mem_erase m)
          | intro i m
            rcases List.mem_cons.mp m with rfl|old
            · exact .inr (List.mem_filterMap.mpr ⟨_,mem,by simp (config := {ground := true})⟩)
            exact hc.vacant (List.mem_of_mem_erase old))
  obtain ⟨v,two,last⟩ := bind_ok rest
  clear ok one rest
  have same : ResultPorts.sameTypes (b.bundle.getD []) (outputs.getD []) := by
    revert layout
    cases b.bundle <;> cases outputs <;> first | exact id | intro; contradiction | intro; rfl
  have cols := deliverFields two same (by
    intro src ty p dst tail t next hit
    clear two last
    dsimp only at hit
    rw [next] at hit
    dsimp only at hit
    split at hit
    · rename_i own
      repeat' first | contradiction | split at hit
      all_goals
        cases hit; refine ⟨_,rfl,rfl,?_⟩
        simp only [Columns,columns,ResultPorts.owners,List.filterMap_cons,own,↓reduceIte,List.filterMap_nil]
        refine ⟨.same rfl rfl rfl,?_⟩
        first | exact .same rfl rfl | exact .add rfl (by simp) rfl
    · rename_i plain
      repeat' first | contradiction | split at hit
      all_goals
        cases hit; refine ⟨_,rfl,rfl,?_⟩
        simp only [Columns,columns,ResultPorts.owners,List.filterMap_cons,plain,List.filterMap_nil]
        exact ⟨.insert rfl rfl rfl,.insert rfl (by simp) rfl⟩)
  clear two
  have results := params.1.trans cols.1
  have effect := params.2.trans cols.2
  change Delivered a v.1 (columns (outputs.getD [])) at results
  repeat' first | contradiction | split at last
  · rename_i localCall
    obtain ⟨_,_,done⟩ := bind_ok last
    cases done
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at localCall
    refine ⟨fun _ m => results.vars m,results.result,?_,effect.relocate rfl rfl rfl rfl⟩
    simp [localCall.1.1,localCall.1.2,results.stack]
  all_goals
    obtain ⟨vars,stack,res,vac⟩ := resumed last
    rw [vars,stack,res]
    refine ⟨fun _ m => results.vars m,results.result,?_,effect.relocate rfl rfl vars vac⟩
    simp [results.stack]
  all_goals cases output <;> cases outputs <;> simp_all

end Accord.Run.Entry
