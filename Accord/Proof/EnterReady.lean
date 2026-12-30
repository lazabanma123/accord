import Accord.Proof.CallInputs

/-! 入口循环的正向证明。在交接前直接给出 enter 的成功结果，
    不能把运行时已经通过 ALIAS 检查当作前提。 -/
namespace Accord.Run.Entry
open Input SHITalgebra NameBalance

variable {f : Frame} {args : List Arg} {cross : Bool}

private abbrev Values := Frame × List Value

private theorem popMany (xs : List Nat) (z : Values) (enough : xs.length ≤ z.1.stack.length) :
    ∃ r, forIn xs z (fun _ x => do
      let item ← pop x.1
      pure (ForInStep.yield (item.2,item.1::x.2))) = (.ok r : Check Values) ∧
      r.2.length = z.2.length + xs.length := by
  induction xs generalizing z with
  | nil => exact ⟨z,rfl,by simp⟩
  | cons _ xs ih =>
    cases eq : z.1.stack with
    | nil => simp [eq] at enough
    | cons v vs =>
      have hit : pop z.1 = .ok (v,{z.1 with stack := vs}) := by simp [pop,eq]; rfl
      obtain ⟨r,done,len⟩ := ih ({z.1 with stack := vs},v :: z.2)
        (by simpa [eq] using enough)
      refine ⟨r,?_,?_⟩
      · rw [List.forIn_cons]
        simp only [hit]
        exact done
      · simp only [List.length_cons] at len ⊢
        omega

theorem pop_ready {count : Nat} (enough : count ≤ f.stack.length) :
    ∃ vs g, popArgs f count = .ok (vs,g) ∧ vs.length = count := by
  simp only [popArgs,Std.Legacy.Range.forIn_eq_forIn_range']
  obtain ⟨⟨g,vs⟩,done,len⟩ := popMany (List.range' 0 count) (f,[]) (by simpa using enough)
  refine ⟨vs,g,?_,by simpa using len⟩
  rw [show [:count].size = count by simp [Std.Legacy.Range.size],done]
  rfl

-- 普通值由值栈供给，写回参数由本帧的值表供给。
def Updates (f : Frame) (args : List Arg) : Prop :=
  ∀ ⦃x⦄, (.update,x) ∈ args → ∃ v, f.vars[x]? = some v

def valueCount (args : List Arg) := args.countP (·.1 == .value)

def Scalars (f : Frame) (args : List Arg) : Prop :=
  valueCount args ≤ f.stack.length ∧ Updates f args

private abbrev State := List Value × Frame × List Site × Std.Legacy.Range

private def Past (seen : List Site) (now : Option Site) :=
  ∀ v, now = some v → ∀ u ∈ seen, Compatible u v

private theorem fill {k : Arg → State → Check (ForInStep State)} {i stop : Nat}
    {z : State} (fit : i + args.length = stop) (pos : z.2.2.2 = [i:stop])
    (enough : z.1.length = valueCount args) (named : Available f args) (vars : Updates f args)
    (sep : (args.filterMap (site f)).Pairwise Compatible)
    (prior : ∀ y ∈ args, Past z.2.2.1 (site f y))
    (step : ∀ m x (a : State) j, a.2.2.2 = [j:stop] → j < stop →
      (m.heap → count f x = 1) → (m = .update → ∃ v, f.vars[x]? = some v) →
      (m = .value → 0 < a.1.length) → Past a.2.2.1 (site f (m,x)) →
      ∃ b, k (m,x) a = .ok (.yield b) ∧ b.2.2.2 = [j+1:stop] ∧
        a.1.length = b.1.length + (if m == .value then 1 else 0) ∧
        b.2.2.1 = (site f (m,x)).toList ++ a.2.2.1) :
    ∃ r, forIn args z k = .ok r := by
  induction args generalizing z i with
  | nil => exact ⟨z,rfl⟩
  | cons arg xs ih =>
    obtain ⟨m,x⟩ := arg
    have tail : valueCount ((m,x)::xs) = valueCount xs + (if m == .value then 1 else 0) :=
      List.countP_cons
    rw [tail] at enough
    rw [List.length_cons] at fit
    obtain ⟨b,hit,next,len,slots⟩ := step m x z i pos (by omega)
      (named (by simp)) (by rintro rfl; exact vars (by simp))
      (by rintro rfl; simp [enough,show (Passing.value == .value) = true from rfl])
      (prior _ (by simp))
    rw [List.forIn_cons,hit]
    have split : (site f (m,x)).toList ++ xs.filterMap (site f) =
        ((m,x)::xs).filterMap (site f) := by
      simp [List.filterMap_cons]; cases site f (m,x) <;> rfl
    rw [← split,List.pairwise_append] at sep
    refine ih (i := i+1) (z := b) (by omega) next (by omega)
      (fun _ _ m => named (List.mem_cons_of_mem _ m))
      (fun _ m => vars (List.mem_cons_of_mem _ m)) sep.2.1 ?_
    intro y mem v now u prev
    rw [slots] at prev
    rcases List.mem_append.mp prev with one|old
    · exact sep.2.2 _ one v (List.mem_filterMap.mpr ⟨y,mem,now⟩)
    · exact prior y (List.mem_cons_of_mem _ mem) v now u old

private theorem collected {k : Arg → State → Check (ForInStep State)} {a b : Frame}
    {vs : List Value} (done : ∃ r, forIn args (vs,b,[],Std.toStream [:args.length]) k = .ok r) :
    ∃ c d, (do let r ← forIn args (vs,b,[],Std.toStream [:args.length]) k
               pure (a,r.2.1)) = (.ok (c,d) : Check (Frame × Frame)) := by
  obtain ⟨r,eq⟩ := done
  rw [eq]
  exact ⟨_,_,rfl⟩

private theorem bindOk {α β} (v : α) (k : α → Check β) : (Except.ok v >>= k) = k v := rfl

theorem enter_ready (base : cross → f.env 0 = some 0)
    (named : Available f args) (sep : (args.filterMap (site f)).Pairwise Compatible)
    (scalars : Scalars f args) : ∃ caller child, enter f args cross = .ok (caller,child) := by
  obtain ⟨vs,g,popped,len⟩ := pop_ready scalars.1
  unfold valueCount at popped len
  have pureOK {α : Type} (v : α) : (pure v : Check α) = .ok v := rfl
  cases cross <;> simp only [enter,popped,bindOk,Bool.false_eq_true,↓reduceIte]
  case' true => rw [ite_eq_left (by simp [base rfl])]
  all_goals
    apply collected
    refine fill (i := 0) (stop := args.length) (by simp) rfl len named scalars.2 sep
      (by simp [Past]) ?_
    intro m x a j idx room avail var pos previous
    have next : Std.Stream.next? a.2.2.2 = some (j,[j+1:args.length]) := by
      rw [idx]; change (if j < args.length then _ else _) = _
      rw [ite_eq_left room]
    dsimp only
    simp only [next]
    by_cases heap : m.heap
    · have noVal : (m == .value) = false := by cases m <;> first | contradiction | rfl
      rw [ite_eq_left heap]
      rcases count_one (avail heap) with ⟨slot,missing⟩|⟨empty,one⟩
      · obtain ⟨s,hit⟩ := Option.isSome_iff_exists.mp slot
        have clash : a.2.2.1.any (fun u => u.1 == s && (u.2.exclusive || m.exclusive)) = false := by
          apply Bool.eq_false_iff.mpr
          intro conflict
          obtain ⟨u,old,h⟩ := List.any_eq_true.mp conflict
          have same : u.1 = s := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
          obtain ⟨one,two⟩ := previous (s,m) (by simp [site,heap,missing,hit]) u old same
          simp [one,two] at h
        simp [missing,hit,clash,site,heap,noVal,pureOK]
      · have mem := List.count_pos_iff.mp (by omega : 0 < f.vacant.count x)
        simp [mem,site,heap,noVal,pureOK]
    · rw [ite_eq_right heap]
      cases m <;> try contradiction
      · cases eq : a.1 with
        | nil => simp [eq] at pos
        | cons v vs => simp [site,Passing.heap,show (Passing.value == .update) = false by rfl,
            show (Passing.value == .value) = true by rfl,pureOK,bindOk]
      · obtain ⟨v,hit⟩ := var rfl
        simp [hit,site,Passing.heap,show (Passing.update == .update) = true by rfl,
          show (Passing.update == .value) = false by rfl,pureOK,bindOk]

open Acceptance

variable {code : CheckedProcedures} {p : Procedure} {root : Frame} {n d : Nat}
    {pre : List Op} {t : Token} {target : Option Nat}
    {fields : Option (List (Nat × Ty))} {slots : List Nat}

def SharesHeap (args : List Arg) (target : Option Nat) (fields : Option (List (Nat × Ty))) :=
  fields.isSome || target.isSome || args.any (·.1.heap)

/-- 不假设本步已执行。给定默认堆、普通值和深度预算，下一步确实会进入
    找到的那个子过程。即使子执行或写回失败，调用本身的分解依然成立。 -/
theorem dispatch (h : Access.Verified code (n+1) d p root)
    (next : ExecutionPrefix p.code (pre ++ [.invoke t args target fields slots]))
    (before : Walk code.items d (Access.Verified code n (d+1)) root root pre f)
    (heap : SharesHeap args target fields → f.env 0 = some 0)
    (values : Scalars f args) (depth : d < 128) :
    ∃ q caller child,
      code.items.find? (·.name == t.text) = some q ∧
      enter f args (Cross q args fields) = .ok (caller,child) ∧
      Routed code.items d f (.invoke t args target fields slots) q
        (stamp child s!"Call {q.name}") (back q caller args target fields) := by
  obtain ⟨⟨q,pick,fit⟩,named,sep⟩ := prepare h next before
  have flag := beq_iff_eq.mp (Bool.and_eq_true_iff.mp fit).2
  have same : Cross q args fields = SharesHeap args target fields := by
    rw [Cross,SharesHeap,flag]
  obtain ⟨caller,child,ran⟩ := enter_ready (cross := Cross q args fields)
    (by rw [same]; exact heap) named sep values
  refine ⟨q,caller,child,pick,ran,?_⟩
  have host := (enter_mixed ran).2.exec
  have noHost : syntaxCall? q (stamp child s!"Call {q.name}") = .ok none := by
    simp only [syntaxCall?,stamp,host,before.last.runtime]
    rfl
  intro run
  unfold Cross at ran
  dsimp only [stamp] at noHost
  simp only [executeOp,pick,fit,↓reduceIte,Nat.not_le.mpr depth,ran,bindOk,noHost]
  rfl

/-- 若已调用子执行函数，改变它抛出的错误会改变整步的结果。
    因此“进入前拒绝”和“进入后失败”两种解释互斥。 -/
theorem not_refused {ps op q start k err} (called : Routed ps d f op q start k) :
    ¬ (∀ run, executeOp ps d run f op = .error err) := by
  intro blocked
  have left := (called fun _ _ => .error "a").symm.trans (blocked _)
  have right := (called fun _ _ => .error "b").symm.trans (blocked _)
  have impossible : ("a" : String) = "b" := Except.error.inj (left.trans right.symm)
  exact absurd impossible (by decide)

/-- 直接调用的中断只能在子过程或归还路径上发生。 -/
theorem failure {err ys} (h : Access.Verified code (n+1) d p root)
    (ran : Paired code.items d (Access.Verified code n (d+1)) root f pre ys)
    (next : ExecutionPrefix p.code (pre ++ [.invoke t args target fields slots]))
    (r : Route code.items d (Access.Verified code n (d+1)) f (.invoke t args target fields slots))
    (failed : step code.items d f (.invoke t args target fields slots) = .error err)
    (heap : SharesHeap args target fields → f.env 0 = some 0)
    (values : Scalars f args) (depth : d < 128) :
    ∃ q caller child,
      let start := stamp child s!"Call {q.name}"
      code.items.find? (·.name == t.text) = some q ∧
      enter f args (Cross q args fields) = .ok (caller,child) ∧
      Routed code.items d f (.invoke t args target fields slots) q start (back q caller args target fields) ∧
      Access.Verified code n (d+1) q start ∧ Access.During code n (d+1) q start f args ∧
      (executeCode code.items (d+1) q.code start = .error err ∨
        ∃ done, executeCode code.items (d+1) q.code start = .ok done ∧
          back q caller args target fields done = .error err) := by
  obtain ⟨_,_,_,_,_,called⟩ := dispatch h next ran.walk heap values depth
  obtain ⟨_,_,_,_,_,cases⟩ := Access.interrupted h ran next r failed
  exact cases.resolve_left (not_refused called)

end Accord.Run.Entry
