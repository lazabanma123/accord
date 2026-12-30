import Accord.Proof.InputWriteback
import Accord.Proof.TypeEquality

/-! 成功归还保留调用者的普通变量，补齐所有普通结果列。只有没有目标、
    没有结果列的调用向值栈压入一个结果。这里直接分解 leave 和 resume。 -/
namespace Accord.Run.Entry
open Physical FrameInputs

/-- 一列实际归还时的对应关系。标量写入自己的值，新增的空列必有空源。 -/
structure Relays (b f g : Frame) (src : Nat) (ty : Ty) (dst : Nat) : Prop where
  value : ¬ty.resource → g.vars[dst]? = b.vars[src]?
  empty : ∀ ⦃i⦄, i ∈ g.vacant →
    i ∈ f.vacant ∨ (ty.resource ∧ i = dst ∧ src ∈ b.vacant)

inductive Relayed (b : Frame) : Frame → Frame → ReturnCheck.Fields → ReturnCheck.Fields → Prop where
  | nil : Relayed b f f [] []
  | cons : Relays b f m x t y → Relayed b m g xs ys →
      Changes m g (columns ys) (ResultPorts.owners ys) →
      Relayed b f g ((x,t)::xs) ((y,t)::ys)

def Receipt (a b g : Frame) (args : List Input.Arg) (xs : ReturnCheck.Fields) :=
  ∃ f m : Frame, ArgTrace a b args args.length f ∧
    Relayed b f m (b.bundle.getD []) xs ∧ Changes f m (columns xs) (ResultPorts.owners xs) ∧
    g.vars = m.vars ∧ g.vacant = m.vacant

variable {a b f g : Frame} {args : List Input.Arg}
    {output target : Option Nat} {outputs : Option (List (Nat × Ty))}

private def Columns (f g : Frame) (xs : ReturnCheck.Fields) :=
  Delivered f g (columns xs) ∧ Changes f g (columns xs) (ResultPorts.owners xs)

private abbrev Cols := Frame × List Nat × List Nat × List (Nat × Ty)

private theorem deliverFields {xs : List (Nat × Ty)} {k : Nat × Ty → Cols → Check (ForInStep Cols)}
    {p r : Cols} (ok : forIn xs p k = .ok r) (same : ResultPorts.sameTypes xs p.2.2.2)
    (subset : p.2.2.1 ⊆ b.vacant)
    (next : ∀ src ty (u : Cols) dst tail t,
      u.2.2.1 ⊆ b.vacant → Std.Stream.next? u.2.2.2 = some ((dst,ty),tail) → k (src,ty) u = .ok t →
      ∃ v : Cols, t = .yield v ∧ v.2.2.2 = tail ∧ Columns u.1 v.1 [(dst,ty)] ∧
        v.2.2.1 ⊆ b.vacant ∧ Relays b u.1 v.1 src ty dst) :
    Columns p.1 r.1 p.2.2.2 ∧ Relayed b p.1 r.1 xs p.2.2.2 := by
  induction xs generalizing p with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    simp [ResultPorts.sameTypes] at same
    rw [same]
    exact ⟨⟨.same rfl rfl rfl,.same rfl rfl⟩,.nil⟩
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
      obtain ⟨v,rfl,stream,after,smaller,write⟩ := next src ty p _ _ _ subset first one
      have tail := ih (p := v) rest (by rw [stream,ResultPorts.sameTypes,Ty.beq_list_iff]; exact eq) smaller
      rw [stream] at tail
      obtain ⟨tail,more⟩ := tail
      refine ⟨?_,.cons write more tail.2⟩
      unfold Columns
      rw [← show columns [(dst,ty)] ++ columns ys = columns ((dst,ty)::ys) by
        unfold columns; exact (List.filterMap_append ..).symm,
        ← show ResultPorts.owners [(dst,ty)] ++ ResultPorts.owners ys =
          ResultPorts.owners ((dst,ty)::ys) by
            unfold ResultPorts.owners; exact (List.filterMap_append ..).symm]
      exact ⟨after.1.trans tail.1,after.2.trans tail.2⟩

private abbrev ArgsState := Frame × List Nat × List Nat × List Nat × Std.Legacy.Range

/-- 取出真实归还循环中正在访问的实参和形参编号。 -/
private theorem positions {xs : List Input.Arg} {init last : ArgsState}
    {k : Input.Arg → ArgsState → Check (ForInStep ArgsState)} {j : Nat}
    (P : Nat → ArgsState → Prop) (ok : forIn xs init k = .ok last)
    (len : j + xs.length = args.length) (suffix : args.drop j = xs)
    (idx : init.2.2.2.2 = [j:args.length]) (base : P j init)
    (each : ∀ mode id (p : ArgsState) (i : Nat) tail, Std.Stream.next? p.2.2.2.2 = some (i,tail) →
      args[i]? = some (mode,id) → P i p → ∀ v, k (mode,id) p = .ok v →
      ∃ u, v = .yield u ∧ u.2.2.2.2 = tail ∧ P (i+1) u) : P args.length last := by
  induction xs generalizing j init with
  | nil =>
    rw [List.forIn_nil] at ok; cases ok
    simp only [List.length_nil,Nat.add_zero] at len
    rw [← len]
    exact base
  | cons arg xs ih =>
    obtain ⟨mode,id⟩ := arg
    have next : Std.Stream.next? init.2.2.2.2 = some (j,[j+1:args.length]) := by
      rw [idx]
      change (if j < args.length then _ else _) = _
      simp only [List.length_cons] at len
      rw [ite_eq_left (by omega)]
    have hit : args[j]? = some (mode,id) := by
      have h := congrArg List.head? suffix
      simpa using h
    rw [List.forIn_cons] at ok
    obtain ⟨v,one,rest⟩ := bind_ok ok
    obtain ⟨q,rfl,index,more⟩ := each mode id init j _ next hit base v one
    apply ih (j := j+1) rest _ _ index more
    · simp only [List.length_cons] at len; omega
    · rw [← List.drop_drop,suffix]; rfl

private theorem resumed {ports handed} (ok : resume a b f ports handed = .ok g) :
    g.vars = f.vars ∧ g.stack = f.stack ∧ g.result = f.result ∧ g.vacant = f.vacant := by
  unfold resume at ok
  obtain ⟨_,_,rest⟩ := bind_ok ok
  obtain ⟨⟨⟩,_,last⟩ := bind_ok rest
  cases last
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem leave_effects (ok : leave a b args output target outputs = .ok g) :
    (∀ ⦃i⦄, i ∈ a.vars ∨ i ∈ columns (outputs.getD []) → i ∈ g.vars) ∧
    g.result = a.result ∧
    g.stack.length = a.stack.length + (if output.isSome || outputs.isSome then 0 else 1) ∧
    Changes a g (updates args ++ columns (outputs.getD []))
      (Activation.returned args ++ ResultPorts.owners (outputs.getD [])) ∧
    Receipt a b g args (outputs.getD []) := by
  by_cases layout : ResultPorts.compatible b.bundle outputs = true
  case neg => simp only [leave,layout] at ok; contradiction
  simp only [leave,layout,↓reduceIte] at ok
  obtain ⟨u,one,rest⟩ := bind_ok ok
  have params := positions (args := args) (j := 0) (fun j z =>
    Delivered a z.1 [] ∧ Changes a z.1 (updates args) (Activation.returned args) ∧
      z.2.2.2.1 ⊆ b.vacant ∧ ArgTrace a b args j z.1)
    one (by simp) rfl rfl
    ⟨.same rfl rfl rfl,.same rfl rfl,List.Subset.refl _,.init rfl rfl⟩ (by
      rintro mode id p i tail next atI ⟨hp,hc,inactive,fromArg⟩ t hit
      have mem := List.mem_of_getElem? atI
      clear ok rest one
      dsimp only at hit
      rw [next] at hit
      dsimp only at hit
      cases mode <;> simp (config := {ground := true}) only [Passing.heap,Passing.exclusive,
        Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] at hit
      all_goals repeat' first | contradiction | split at hit
      all_goals
        cases hit
        refine ⟨_,rfl,rfl,⟨?_,hp.stack,hp.result⟩,⟨?_,?_⟩,?_,?_⟩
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
            exact hc.vacant (List.mem_of_mem_erase old)
        · first | exact inactive | exact fun _ m => inactive (List.mem_of_mem_erase m)
        · first
          | exact .value fromArg atI rfl rfl
          | exact .set fromArg atI (by assumption) rfl rfl
          | exact .clear fromArg atI rfl rfl rfl
          | exact .blank fromArg atI (.inl ⟨rfl,inactive (List.contains_iff_mem.mp (by assumption))⟩) rfl rfl
          | refine .blank fromArg atI (.inr ⟨rfl,?_⟩) rfl rfl
            apply List.contains_iff_mem.mp
            simp_all)
  obtain ⟨v,two,last⟩ := bind_ok rest
  clear ok one rest
  have same : ResultPorts.sameTypes (b.bundle.getD []) (outputs.getD []) := by
    revert layout
    cases b.bundle <;> cases outputs <;> first | exact id | intro; contradiction | intro; rfl
  obtain ⟨cols,sent⟩ := deliverFields two same params.2.2.1 (by
    intro src ty p dst tail t subset next hit
    clear two last
    dsimp only at hit
    rw [next] at hit
    dsimp only at hit
    split at hit
    · rename_i own
      repeat' first | contradiction | split at hit
      all_goals
        cases hit; refine ⟨_,rfl,rfl,?_,?_,?_⟩
        · simp only [Columns,columns,ResultPorts.owners,List.filterMap_cons,own,↓reduceIte,List.filterMap_nil]
          refine ⟨.same rfl rfl rfl,?_⟩
          first | exact .same rfl rfl | exact .add rfl (by simp) rfl
        · first | exact subset | exact fun _ m => subset (List.mem_of_mem_erase m)
        · refine ⟨fun h => False.elim (h own),?_⟩
          first
          | exact fun _ m => .inl m
          | intro i m
            rcases List.mem_cons.mp m with rfl|old
            · exact .inr ⟨own,rfl,subset (List.contains_iff_mem.mp (by assumption))⟩
            exact .inl old
    · rename_i plain
      repeat' first | contradiction | split at hit
      all_goals
        cases hit; refine ⟨_,rfl,rfl,?_,?_,?_⟩
        · simp only [Columns,columns,ResultPorts.owners,List.filterMap_cons,plain,List.filterMap_nil]
          exact ⟨.insert rfl rfl rfl,.insert rfl (by simp) rfl⟩
        · exact subset
        · exact ⟨fun _ => by simp; symm; assumption,fun _ m => .inl m⟩)
  clear two
  have results := params.1.trans cols.1
  have effect := params.2.1.trans cols.2
  have recv : Receipt a b v.1 args (outputs.getD []) :=
    ⟨_,_,params.2.2.2,sent,cols.2,rfl,rfl⟩
  obtain ⟨initial,z,sub,rel,stable,vr,vc⟩ := recv
  change Delivered a v.1 (columns (outputs.getD [])) at results
  repeat' first | contradiction | split at last
  · rename_i localCall
    obtain ⟨_,_,done⟩ := bind_ok last
    cases done
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at localCall
    refine ⟨fun _ m => results.vars m,results.result,?_,effect.relocate rfl rfl rfl rfl,⟨_,_,sub,rel,stable,vr,vc⟩⟩
    simp [localCall.1.1,localCall.1.2,results.stack]
  all_goals
    obtain ⟨vars,stack,res,vac⟩ := resumed last
    rw [vars,stack,res]
    refine ⟨fun _ m => results.vars m,results.result,?_,effect.relocate rfl rfl vars vac,
      ⟨_,_,sub,rel,stable,vars.trans vr,vac.trans vc⟩⟩
    simp [results.stack]
  all_goals cases output <;> cases outputs <;> simp_all

theorem leave_values (ok : leave a b args output target outputs = .ok g) :
    (∀ ⦃i⦄, i ∈ a.vars ∨ i ∈ columns (outputs.getD []) → i ∈ g.vars) ∧
    g.result = a.result ∧
    g.stack.length = a.stack.length + (if output.isSome || outputs.isSome then 0 else 1) ∧
    Changes a g (updates args ++ columns (outputs.getD []))
      (Activation.returned args ++ ResultPorts.owners (outputs.getD [])) := by
  obtain ⟨vars,res,len,effect,_⟩ := leave_effects ok
  exact ⟨vars,res,len,effect⟩

end Accord.Run.Entry
