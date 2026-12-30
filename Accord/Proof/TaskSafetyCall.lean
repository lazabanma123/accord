import Accord.Proof.TaskSafetyEntry

/-! 子过程退出时，旧任务仍须能在父帧中定位。新任务必须由可导出的独占列带回，
    未交出的旧槽不可能成为这样的列。借读端只可从共享形参回溯。 -/
namespace Accord.TaskSafety
open Run Run.Physical Run.Access Lower Acceptance

variable {P : Outside} {ms : List Passing} {s : State} {e : Link} {table : Table}
    {t : Token} {args : Args} {target : Option Nat} {fields : Fields} {slots : List Nat}
    {a b f g done : Frame} {q : Procedure} {k x : Nat} {d : Option Nat}

private theorem kept (pass : permits table s (.invoke t args target fields slots))
    (stable : Access.Keeps ms f g)
    (unchanged : ∀ ⦃i⦄, ¬Receiver args target fields i → g.env i = f.env i)
    (holes : ∀ ⦃i⦄, i ∈ g.vacant →
      i ∈ f.vacant ∨ i ∈ Activation.added [] (.invoke t args target fields slots))
    (old : Saved P ms s table f t.text args k d) :
    (P k d ∧ Protected ms g k ∧ Shields ms g d) ∨
      ∃ l ∈ advance table s (.invoke t args target fields slots), Visible ms g k d l := by
  rcases old with ⟨ext,a,b⟩|⟨l,hit,v,held⟩
  · exact .inl ⟨ext,(stable.stable a).1,fun _ eq => (stable.stable (b eq)).1⟩
  obtain ⟨src,rest⟩ := constraints (permit_each pass hit)
  obtain ⟨no,clear⟩ := rest held
  refine .inr ⟨l,List.mem_append_left _ (List.mem_filterMap.mpr ⟨l,hit,by simp [Link.step,held]⟩),
    v.positive,(unchanged no).trans v.name,fun hot mem => ?_,?_⟩
  · exact (holes mem).elim (v.active hot) clear
  apply v.source.keep stable src
  intro y check
  simp at check
  exact unchanged fun r => check.2 (named r)

private theorem import_loan (mix : MixedInputs f b args (Cross q args fields))
    (run : Access.Keeps (args.map Prod.fst) b done)
    (unchanged : ∀ ⦃i⦄, ¬Receiver args target fields i → g.env i = f.env i)
    (safe : (e.loan.pull args).all fun i => !(receivers args target fields).contains i)
    (send : e.exportable (args.map Prod.fst)) (v : Visible (args.map Prod.fst) done k d e) :
    (e.loan.pull args).Refers ms g d := by
  have src := v.source
  cases tag : e.loan with
  | none => rw [tag] at src; exact src
  | hidden => simp [Link.exportable,tag] at send
  | input i =>
    have read : canWrite (args.map Prod.fst) i = false := by
      simpa [Link.exportable,tag] using (Bool.and_eq_true_iff.mp send).2
    rw [tag] at src
    intro val atVal
    have name := src atVal
    rw [run.binding read] at name
    cases i with
    | zero => simp [canWrite] at read
    | succ i =>
      obtain ⟨m,y,hit,_,orig⟩ := Access.source mix name
      simp [Loan.pull,Loan.all,hit,tag] at safe
      simpa [Loan.pull,hit] using
        (unchanged (i := y) (fun r => safe (named r))).trans orig

private theorem receiver (valid : Access.Valid ms f) (permitOp : Permit ms args target fields)
    (mix : MixedInputs f b args (Cross q args fields))
    (cross : Cross q args fields)
    (run : Access.Keeps (args.map Prod.fst) b done)
    (root : done.env 0 = some 0)
    {stk : List Value} (handoff : Return.Shared {f with stack := stk} done g args)
    (written : Writes (Receiver args target fields) {f with stack := stk} done args g)
    (send : e.exportable (args.map Prod.fst)) (v : Visible (args.map Prod.fst) done k d e) :
    ∃ i ∈ receivers args target fields, g.env i = some k := by
  have out : Export args done k := ⟨_,(Bool.and_eq_true_iff.mp send).1,v.name⟩
  have live : (g.heap.data k).isSome := by rw [handoff.heap]; exact run.valid.live v.name
  have fresh : Return.Handed f args k ∨ f.heap.data k = none := by
    by_cases handed : Return.Handed f args k
    · exact .inl handed
    right
    apply Classical.byContradiction; intro old
    exact cannot_export mix cross run root (Option.isSome_iff_ne_none.mpr old) handed out
  obtain ⟨i,name,unique⟩ := handoff.unique k live fresh
  refine ⟨i,named ?_,name⟩
  apply Classical.byContradiction; intro no
  have before := (written.binding no).symm.trans name
  rcases fresh with ⟨m,y,hit,hp,ex,atY⟩|empty
  · exact False.elim (no (.inl ⟨m,by
      have eq := valid.unique ((permitOp.arg hit).2 ex) atY before
      exact eq ▸ hit,hp,ex⟩))
  · have h := valid.live before
    simp [empty] at h

theorem restore_tasks (pass : permits table s (.invoke t args target fields slots))
    (fit : (Op.invoke t args target fields slots).exactHandoff)
    (start : Fits P ms s f) (valid : Access.Valid ms f)
    (ok : Permit ms args target fields)
    (entry : enter f args (Cross q args fields) = .ok (a,b))
    (limits : Within f) (send : q.output.all (canExport (args.map Prod.fst)))
    (run : Access.Keeps (args.map Prod.fst) b done)
    (land : leave a done args q.output target fields = .ok g)
    (ret : Return.Returned a done g args (Cross q args fields))
    (stable : Access.Keeps ms f g)
    (holes : ∀ ⦃i⦄, i ∈ g.vacant →
      i ∈ f.vacant ∨ i ∈ Activation.added [] (.invoke t args target fields slots))
    (one : ∀ i ∈ PortScan.mentioned (.invoke t args target fields slots), NameBalance.count g i ≤ 1)
    {result : State}
    (post : Fits (Saved P ms s table f t.text args) (args.map Prod.fst) result done)
    (covered : result ⊆ table.result t.text)
    (exported : ∀ e ∈ result, Link.exportable (args.map Prod.fst) e) :
    Fits P ms (advance table s (.invoke t args target fields slots)) g := by
  obtain ⟨rest,mix⟩ := enter_mixed entry
  rw [rest] at land ret
  let caller := {f with stack := a.stack}
  have within : Within caller := ⟨limits.names,limits.data,limits.epochs⟩
  obtain ⟨writes,root⟩ := writeback within send run.valid land
  intro k d mem
  by_cases cross : Cross q args fields
  · have back := ret.shared cross
    rw [back.tasks] at mem
    rcases post mem with old|⟨e,hit,v⟩
    · exact kept pass stable writes.binding holes old.1
    have vis := exported e hit
    obtain ⟨x,recv,atX⟩ := receiver valid ok mix cross run (root cross) back writes vis v
    obtain ⟨nz,all⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).2
    have reads := List.all_eq_true.mp all e (covered hit)
    refine .inr ⟨⟨x,e.loan.pull args,true⟩,List.mem_append_right _ ?_,?_,atX,
      fun _ => notVacant atX (one _ (mention recv fit)),?_⟩
    · exact List.mem_flatMap.mpr ⟨e,covered hit,List.mem_map.mpr ⟨x,recv,rfl⟩⟩
    · rintro rfl
      simp [recv] at nz
    · exact import_loan mix run writes.binding reads vis v
  · have back := (ret.isolated cross).1
    rw [back.tasks] at mem
    apply kept pass stable writes.binding holes
    apply (start mem).imp_right
    rintro ⟨e,hit,v⟩
    refine ⟨e,hit,v,?_⟩
    unfold consume
    split
    · simp [Cross,Passing.heap] at cross
    · simp

end Accord.TaskSafety
