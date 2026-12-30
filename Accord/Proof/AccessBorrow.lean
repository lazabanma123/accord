import Accord.Proof.AccessSound

/-! 调用者自己可写的对象，也可以只在一次调用期间借给多个共享形参。
    入口排除独占重叠，E 排除用结果覆盖借出的名字，子帧证明保留对象。 -/
namespace Accord.Run.Access
open Lower Projection NameBalance Acceptance Physical

variable {args : List Input.Arg} {x s : Nat} {f g child done caller : Frame}
    {a b : Replay.Cursor} {t : Token} {target : Option Nat} {outputs : Option (List (Nat × Ty))}
    {slots : List Nat} {cross : Bool} {p : Procedure}

private theorem argument {m j} (mix : MixedInputs f child args cross) (heap : Passing.heap m)
    (hit : args[j]? = some (m,x)) (active : x ∉ f.vacant) (atX : f.env x = some s) :
    child.env (j+1) = some s := by
  have h := mix.binding _ _ hit
  simp [Input.Bound,heap,active,atX] at h
  exact h.1

/-- 同一个名字作为共享实参传入后，不可能还从另一个参数位置独占传入。
    不同名字落在同一槽的情形也由 MixedInputs.alias 排除。 -/
theorem no_exclusive (mix : MixedInputs f child args cross)
    (shared : (.shared,x) ∈ args) (active : x ∉ f.vacant) (atX : f.env x = some s) :
    ¬∃ m, (m,x) ∈ args ∧ m.heap ∧ m.exclusive := by
  rintro ⟨m,mem,heap,ex⟩
  obtain ⟨i,left⟩ := List.getElem?_of_mem shared
  obtain ⟨j,right⟩ := List.getElem?_of_mem mem
  have one := argument mix rfl left active atX
  have two := argument mix heap right active atX
  have eq : m = .shared := by
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · exact (mix.alias lt left right one two).2
    · subst j; rw [left] at right; cases right; rfl
    · exact (mix.alias gt right left two one).1
  subst m
  contradiction

theorem noConsumption (none : (.taken,x) ∉ args) :
    net x (args.filterMap Passing.effect) = 0 := by
  induction args with
  | nil => rfl
  | cons arg tail ih =>
    obtain ⟨m,k⟩ := arg
    have rest := ih (fun mem => none (List.mem_cons_of_mem _ mem))
    cases m
    case taken =>
      have diff : x ≠ k := by rintro rfl; exact none (.head _)
      simp [Passing.effect,net_cons,change,NameBalance.unit,diff,rest]
    all_goals first | exact rest | simp [Passing.effect,net_cons,change,rest]

private theorem noResult {ys} (none : (.taken,x) ∉ args) (name : (a.frame.env x).isSome)
    (fit : (Op.invoke t args target outputs slots).exactHandoff)
    (ran : Replay.run a (Op.invoke t args target outputs slots).effects = some (b,ys)) :
    x ∉ target.toList ++ ((outputs.getD []).filter (·.2.resource)).map Prod.fst := by
  let ids := target.toList ++ ((outputs.getD []).filter (·.2.resource)).map Prod.fst
  change (Op.invoke t args target outputs slots).effects.map Replay.eraseHint =
    (args.filterMap Passing.effect).map Replay.eraseHint ++ ids.map born at fit
  have count := replay ran x
  rw [←erase_net,fit,net_append,erase_net,noConsumption none,net_births] at count
  have before : mark a.frame.env x = 1 := by simp [mark,name]
  have after : mark b.frame.env x ≤ 1 := by unfold mark; split <;> decide
  intro mem
  have pos : 0 < ids.count x := List.count_pos_iff.mpr mem
  omega

private theorem present (agree : Reflects f a x) (atX : f.env x = some s) :
    (a.frame.env x).isSome ∧ x ∉ f.vacant := by
  unfold Reflects at agree
  split at agree
  · exact ⟨by assumption,by simpa [atX] using agree⟩
  · rw [atX] at agree; cases agree.1

theorem fixed {ys} (mix : MixedInputs f child args cross)
    (shared : (.shared,x) ∈ args) (atX : f.env x = some s) (agree : Reflects f a x)
    (fit : (Op.invoke t args target outputs slots).exactHandoff)
    (ran : Replay.run a (Op.invoke t args target outputs slots).effects = some (b,ys)) :
    x ∉ f.vacant ∧ ¬Receiver args target outputs x := by
  have h := present agree atX
  have no := no_exclusive mix shared h.2 atX
  have out := noResult (x := x) (fun m => no ⟨.taken,m,rfl,rfl⟩) h.1 fit ran
  refine ⟨h.2,?_⟩
  rintro (ex | single | ⟨ty,mem,hp⟩)
  · exact no ex
  · exact out (List.mem_append_left _ (by simp [single]))
  · exact out (List.mem_append_right _ (List.mem_map.mpr ⟨(x,ty),List.mem_filter.mpr ⟨mem,hp⟩,rfl⟩))

private theorem sharedEntry {i} (mix : MixedInputs f child args (Cross p args outputs))
    (hit : args[i]? = some (.shared,x)) (active : x ∉ f.vacant) (atX : f.env x = some s) :
    Cross p args outputs ∧ canWrite (args.map Prod.fst) (i+1) = false ∧
      child.env (i+1) = some s ∧ SameCell f child s := by
  have any : args.any (·.1.heap) := List.any_eq_true.mpr ⟨(.shared,x),List.mem_of_getElem? hit,rfl⟩
  have cross : Cross p args outputs := by simp [Cross,any]
  refine ⟨cross,Bool.eq_false_iff.mpr (fun write => (param hit).mp write rfl),
    argument mix rfl hit active atX,?_⟩
  constructor <;> first | rw [mix.heap,ite_eq_left cross] | rw [mix.trees,ite_eq_left cross]

private theorem onReturn {ys} (bound : Within f)
    (entry : enter f args (Cross p args outputs) = .ok (caller,child))
    (shared : (.shared,x) ∈ args) (atX : f.env x = some s) (agree : Reflects f a x)
    (fit : (Op.invoke t args target outputs slots).exactHandoff)
    (ran : Replay.run a (Op.invoke t args target outputs slots).effects = some (b,ys))
    (send : p.output.all (canExport (args.map Prod.fst)))
    (initial : Valid (args.map Prod.fst) child)
    (run : Keeps (args.map Prod.fst) child done)
    (ok : leave caller done args p.output target outputs = .ok g)
    (out : Return.Returned caller done g args (Cross p args outputs)) :
    g.env x = some s ∧ SameCell f g s := by
  obtain ⟨rest,mix⟩ := enter_mixed entry
  obtain ⟨active,unchanged⟩ := fixed mix shared atX agree fit ran
  obtain ⟨i,hit⟩ := List.getElem?_of_mem shared
  obtain ⟨cross,read,name,start⟩ := sharedEntry mix hit active atX
  have cell := (run.borrow initial read name).2
  have back := out.shared cross
  have stop : SameCell done g s := by
    constructor <;> first | rw [back.heap] | rw [back.treeTable]
  rw [rest] at ok
  have limits : Within {f with stack := caller.stack} := ⟨bound.names,bound.data,bound.epochs⟩
  have names := (writeback limits send run.valid ok).1
  exact ⟨(names.binding unchanged).trans atX,start.trans (cell.trans stop)⟩

variable {code : CheckedProcedures} {d n : Nat} {root last : Frame}
    {pre post : List Op} {ys : List SHITalgebra.Owner.Instr}

/-- 调用者以 ref 传入的活对象，在任意深度的子调用返回后仍是原对象。
    无须假设调用者的这个名字本来就是只读的。 -/
theorem shared_at
    (site : Site code.items d (Verified code n (d+1)) root last pre
      (.invoke t args target outputs slots) post ys f g a b)
    (agree : Reflects f a x) (shared : (.shared,x) ∈ args) (atX : f.env x = some s) :
    g.env x = some s ∧ SameCell f g s := by
  have stepOK := site.ran
  obtain ⟨_,_,_,ran,_⟩ := site.replay
  unfold step at stepOK
  cases site.route with
  | basic => contradiction
  | refused _ none => rw [none] at stepOK; contradiction
  | @invoke _ _ _ _ _ _ _ kid pick room modes entry mix called proof handoff =>
    rw [called] at stepOK
    obtain ⟨done,ranBody,back⟩ := bind_ok stepOK
    obtain ⟨landed,returned,rfl,report⟩ := handoff done g ranBody back
    have send := ((Bool.and_eq_true _ _).mp (code.access _ proof.member)).1
    have valid := proof.entry.2.1
    have kept := proof.entry.2.2 ranBody
    rw [← modes] at send valid kept
    have init : Valid (args.map Prod.fst) kid := ⟨valid.live,valid.unique,valid.outputs⟩
    have full := (init.stamped _).trans kept
    obtain ⟨name,cell⟩ := onReturn site.left.last.toWithin entry shared atX agree site.ports ran
      send init full returned report
    exact ⟨name,cell.trans ⟨rfl,rfl,rfl⟩⟩


private theorem touches_shared (shared : (.shared,x) ∈ args) :
    touches (Op.invoke t args target outputs slots).effects x := by
  refine ⟨.read x,List.mem_append_left _ ?_,1,rfl⟩
  exact List.mem_filterMap.mpr ⟨(.shared,x),shared,rfl⟩

/-- 只给出程序入口和实际路径中的调用位置。端口对齐、别名权限与
    借读稳定性都在同一前后帧上取得，允许循环中多次经过同一处调用。 -/
theorem call {ops} (h : Verified code (n+1) d p root)
    (path : ExecutionPrefix p.code ops)
    (run : Paired code.items d (Verified code n (d+1)) root last ops ys)
    (cut : ops = pre ++ .invoke t args target outputs slots :: post) :
    let op := Op.invoke t args target outputs slots
    ∃ f g a b, Site code.items d (Verified code n (d+1)) root last pre op post ys f g a b ∧
      Keeps p.modes root f ∧ Keeps p.modes f g ∧ Keeps p.modes g last ∧
      (∀ i, touches op.effects i → Reflects f a i ∧ Reflects g b i) ∧
      ∀ x, (.shared,x) ∈ args → ∀ s, f.env x = some s →
        g.env x = some s ∧ SameCell f g s := by
  obtain ⟨f,g,a,b,site,both⟩ := run.call_names cut (h.entry.1.prepared.ready path)
  rw [cut] at path
  obtain ⟨before,across,after⟩ := at_site h path site
  exact ⟨f,g,a,b,site,before,across,after,both,
    fun x shared _ => shared_at site (both x (touches_shared shared)).1 shared⟩

/-- 子调用即使没有返回，沿子帧中任意已完成的前缀仍能读到所借的同一个对象。
    编号 i 从零开始，形参名为 i+1。 -/
def During (code : CheckedProcedures) (n d : Nat) (p : Procedure) (start f : Frame)
    (args : List Input.Arg) : Prop :=
  ∀ ⦃i x s⦄, args[i]? = some (.shared,x) → f.env x = some s →
    ∀ ⦃ops g⦄, ExecutionPrefix p.code ops →
      Walk code.items d (Verified code (n-1) (d+1)) start start ops g →
        g.env (i+1) = some s ∧ SameCell f g s

/-- 同一个入口论证适用于正常返回、中断和写回失败。 -/
theorem during (mix : MixedInputs f child args (Cross p args outputs))
    (modes : args.map Prod.fst = p.modes)
    (proof : Verified code n d p (stamp child label))
    (agree : ∀ i, touches (Op.invoke t args target outputs slots).effects i → Reflects f a i) :
    During code n d p (stamp child label) f args := by
  intro i x s hit pos ops g path ran
  have atX := agree x (touches_shared (List.mem_of_getElem? hit))
  obtain ⟨_,read,name,start⟩ := sharedEntry mix hit (present atX pos).2 pos
  rw [modes] at read
  have valid := proof.entry.2.1
  have keep := (walk reuse ran valid (path.allOps (allowed proof.member))).2
  have same : SameCell f (stamp child label) s := start.trans ⟨rfl,rfl,rfl⟩
  obtain ⟨now,stable⟩ := keep.borrow valid read name
  exact ⟨now,same.trans stable⟩

/-- 从 Stop.op 的证据区分调用前拒绝、子过程内中断和归还失败。
    父帧只回放已经成功的 pre。失败调用本身只用来确定入口对齐。 -/
theorem interrupted {err} (h : Verified code (n+1) d p root)
    (run : Paired code.items d (Verified code n (d+1)) root f pre ys)
    (next : ExecutionPrefix p.code (pre ++ [.invoke t args target outputs slots]))
    (r : Route code.items d (Verified code n (d+1)) f (.invoke t args target outputs slots))
    (failed : step code.items d f (.invoke t args target outputs slots) = .error err) :
    let op := Op.invoke t args target outputs slots
    ∃ a zs, Replay.run {} (pre.flatMap Op.effects) = some (a,zs) ∧ SHITalgebra.Owner.SafeRun zs ∧
      (∀ i, touches op.effects i → Reflects f a i) ∧
      ((∀ run, executeOp code.items d run f op = .error err) ∨
       ∃ q caller child,
        let start := stamp child s!"Call {q.name}"
        code.items.find? (·.name == t.text) = some q ∧
        enter f args (Cross q args outputs) = .ok (caller,child) ∧
        Routed code.items d f op q start (back q caller args target outputs) ∧
        Verified code n (d+1) q start ∧ During code n (d+1) q start f args ∧
        (executeCode code.items (d+1) q.code start = .error err ∨
          ∃ done, executeCode code.items (d+1) q.code start = .ok done ∧
            back q caller args target outputs done = .error err)) := by
  have ready := h.entry.1.prepared.ready next
  obtain ⟨_,a,zs,_,_,_,replay,_,_,safe⟩ := run.split pre [] (List.append_nil _).symm
  have counts := occupancy run.walk run.ports replay (ready.front rfl)
  have agree : ∀ i, touches (Op.invoke t args target outputs slots).effects i → Reflects f a i := by
    intro i hit
    exact reflects (by rw [counts,ready pre t args target outputs slots [] rfl i hit,Int.add_zero])
  refine ⟨a,zs,replay,safe,agree,?_⟩
  unfold step at failed
  cases r with
  | basic => contradiction
  | refused e reject =>
    rw [reject] at failed
    cases failed
    exact .inl reject
  | @invoke _ _ _ _ _ _ _ kid pick room modes entry mix called proof handoff =>
    refine .inr ⟨_,_,_,pick,entry,called,proof,during mix modes proof agree,?_⟩
    rw [called] at failed
    cases ran : executeCode code.items (d+1) _ _ with
    | error e =>
      rw [ran] at failed
      cases failed
      exact .inl rfl
    | ok done =>
      rw [ran] at failed
      exact .inr ⟨done,rfl,failed⟩

end Accord.Run.Access
