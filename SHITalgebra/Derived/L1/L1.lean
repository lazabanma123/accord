import SHITalgebra.Core.E.Check

/-! 新 L1 的词法片段。名字、整槽位置和平台操作契约已经解析。
    分支和循环读一次条件，检查时保留两种结果。源码没有 free 或反向 move。 -/
namespace SHITalgebra.L1
open Owner E
open E.Capability (Key Code Trace)

inductive Stmt where
  | skip
  | read (x : Name)
  | write (x : Name) (n : Nat)
  | invoke (key : Key)
  | scope (x : Name) (s : Slot) (n : Nat) (onDrop : Option Key) (body : Stmt)
  | lend (x arg : Name) (body : Stmt)
  | seq (a b : Stmt)
  | branch (test : Name) (a b : Stmt)
  | loop (test : Name) (body : Stmt)

-- 源层只检查名字、槽和契约，不执行 E 检查器。每个语句正常退出时恢复入口绑定。
def valid (env : Env) (busy : Slot → Bool) (host : List Key) : Stmt → Bool
  | .skip => true
  | .read x | .write x _ => (env x).isSome
  | .invoke k => host.contains k
  | .scope x s _ key p =>
    (env x).isNone && !busy s && key.toList.all (host.contains ·) &&
      valid (put env x (some s)) (put busy s true) host p
  | .lend x y p =>
    (env x).isSome && (env y).isNone && valid (transfer env x y) busy host p
  | .seq a b => valid env busy host a && valid env busy host b
  | .branch x a b => (env x).isSome && valid env busy host a && valid env busy host b
  | .loop x p => (env x).isSome && valid env busy host p

def accepts (host : List Key) := valid empty (fun _ => false) host

private def atom (i : Instr) : Code := .resource (.block [i])

def release (x : Name) : Option Key → Code
  | none => atom (.free x)
  | some k => .seq (.request k) (atom (.free x))

-- while 先读一次条件，以后每轮末尾再读一次，零轮也有一次读。
def lower : Stmt → Code
  | .skip => .resource (.block [])
  | .read x => atom (.read x)
  | .write x n => atom (.write x n)
  | .invoke k => .request k
  | .scope x s n key p => .seq (atom (.create x s n)) (.seq (lower p) (release x key))
  | .lend x y p => .seq (atom (.move x y)) (.seq (lower p) (atom (.move y x)))
  | .seq a b => .seq (lower a) (lower b)
  | .branch x a b => .seq (atom (.read x)) (.branch (lower a) (lower b))
  | .loop x p => .seq (atom (.read x)) (.loop (.seq (lower p) (atom (.read x))))

-- 证明用的预期计划。实际入口仍从 E.Program.check 取得计划。
def dropPlan (x : Name) : Option Key → Plan
  | none => .block [.free x]
  | some _ => .seq (.block []) (.block [.free x])

def layout : Stmt → Plan
  | .skip | .invoke _ => .block []
  | .read x => .block [.read x]
  | .write x n => .block [.write x n]
  | .scope x s n key p => .seq (.block [.create x s n]) (.seq (layout p) (dropPlan x key))
  | .lend x y p => .seq (.block [.move x y]) (.seq (layout p) (.block [.move y x]))
  | .seq a b => .seq (layout a) (layout b)
  | .branch x a b => .seq (.block [.read x]) (.branch (layout a) (layout b))
  | .loop x p => .seq (.block [.read x]) (.loop (.seq (layout p) (.block [.read x])))

variable {p : Stmt} {host : List Key}
section
variable {f : State} {x y : Name} {s : Slot}

private theorem read_ok (bound : (f.env x).isSome = true) :
    f.advance [.read x] = some f := by
  obtain ⟨z,h⟩ := Option.isSome_iff_exists.mp bound
  have live := (f.owns.cover z).mpr ⟨x,h⟩
  simp [Frame.advance_iff, evalWith, Owner.lower, resolve, h, execute,
    Table.step, Table.lookup, live, Table.applyAt]

theorem scope_steps (fresh : f.env x = none) (vacant : f.table.live s = false)
    (n : Nat) : ∃ g : State, f.advance [.create x s n] = some g ∧
    g.env = put f.env x (some s) ∧ g.table.live = put f.table.live s true ∧
    g.advance [.free x] = some f := by
  let t : Table := { f.table with live := put f.table.live s true }
  have entry : evalWith Table.step f.env f.table [.create x s n] =
      some (put f.env x (some s), t) := by
    simp [evalWith, Owner.lower, resolve, fresh, execute, Table.step, vacant, t]
  have owns : OwnOK (put f.env x (some s)) t := by
    apply lower_preserves f.owns (code := [.create x s n]) (ops := [.create s n])
    · simp [Owner.lower, resolve, fresh]
    · simp [Fragment, execute, Table.step, vacant, t]
  let g : State := ⟨_,t,owns,f.covers⟩
  refine ⟨g,Frame.advance_iff.mpr entry,rfl,rfl,Frame.advance_iff.mpr ?_⟩
  have undo : put (put f.env x (some s)) x none = f.env := by
    funext z; by_cases eq : z = x <;> simp [put, eq, fresh]
  have back : t.applyAt s .free = f.table := by
    have live : put t.live s false = f.table.live := by
      funext z; by_cases eq : z = s <;> simp [t, put, eq, vacant]
    have refs : (fun a => if t.refs a = some s then none else t.refs a) = f.table.refs := by
      funext a; simp [t, f.covers a (by simp)]
    exact (Table.mk.injEq ..).mpr ⟨live,refs⟩
  have atX : g.env x = some s := by simp [g,put]
  have alive : g.table.live s = true := by simp [g,t,put]
  simp [evalWith, Owner.lower, resolve, atX, execute, Table.step, Table.lookup, alive]
  exact ⟨undo,back⟩

private theorem lend_steps (bound : (f.env x).isSome = true) (fresh : f.env y = none) :
    ∃ g : State, f.advance [.move x y] = some g ∧ g.env = transfer f.env x y ∧
    g.table = f.table ∧ g.advance [.move y x] = some f := by
  obtain ⟨z,h⟩ := Option.isSome_iff_exists.mp bound
  obtain ⟨_,owns,old,new,_⟩ := move_spec f.owns h fresh
  let g : State := ⟨_,_,owns,f.covers⟩
  refine ⟨g,Frame.advance_iff.mpr (move_unchanged _ _ h fresh),rfl,rfl,?_⟩
  exact Frame.advance_iff.mpr (by
    change evalWith _ (transfer f.env x y) f.table _ = _
    rw [move_unchanged _ _ new old, transfer_back])

-- 组合时允许入口还有外层资源。相等的是所有权表，载荷可以改变。
theorem balanced (ok : valid f.env f.table.live host p = true) :
    build f (lower p).resources = some (f,layout p) := by
  induction p generalizing f with
  | skip | invoke => rfl
  | read x =>
    simp only [valid] at ok
    simp [lower, atom, Code.resources, build, layout, read_ok ok]
  | write x n =>
    obtain ⟨z,h⟩ := Option.isSome_iff_exists.mp (show (f.env x).isSome = true from ok)
    have live := (f.owns.cover z).mpr ⟨x,h⟩
    have w : f.advance [.write x n] = some f := by
      simp [Frame.advance_iff, evalWith, Owner.lower, resolve, h, execute,
        Table.step, Table.lookup, live, Table.applyAt]
    simp [lower, atom, Code.resources, build, layout, w]
  | scope x s n key p ih =>
    simp only [valid, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨fresh,vacant⟩,_⟩,body⟩ := ok
    obtain ⟨g,entry,env,live,exit⟩ := scope_steps fresh vacant n
    have mid := ih (f := g) (by rw [env,live]; exact body)
    have endStep : build g (release x key).resources = some (f,dropPlan x key) := by
      have noop : g.advance [] = some g := Frame.advance_iff.mpr rfl
      cases key <;> simp [release, atom, Code.resources, build, dropPlan, noop, exit]
    simp [lower, atom, Code.resources, layout, build, entry, mid, endStep]
  | lend x y p ih =>
    simp only [valid, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨bound,fresh⟩,body⟩ := ok
    obtain ⟨g,entry,env,t,exit⟩ := lend_steps bound fresh
    have mid := ih (f := g) (by rw [env,t]; exact body)
    simp [lower, atom, Code.resources, layout, build, entry, mid, exit]
  | seq a b ih jh =>
    simp only [valid, Bool.and_eq_true] at ok
    simp [lower, Code.resources, layout, build, ih ok.1, jh ok.2]
  | branch x a b ih jh =>
    simp only [valid, Bool.and_eq_true] at ok
    simp [lower, atom, Code.resources, layout, build, read_ok ok.1.1, ih ok.1.2, jh ok.2, same]
  | loop x p ih =>
    simp only [valid, Bool.and_eq_true] at ok
    simp [lower, atom, Code.resources, layout, build, read_ok ok.1, ih ok.2, same]

theorem authorized (ok : valid f.env f.table.live host p = true) :
    ∀ k ∈ (lower p).needs, k ∈ host := by
  suffices ∀ (e : Env) (t : Slot → Bool), valid e t host p = true →
      ∀ k ∈ (lower p).needs, k ∈ host from this _ _ ok
  clear ok
  induction p with
  | scope x s n key p ih =>
    intro e t ok
    simp only [valid,Bool.and_eq_true] at ok
    have body := ih _ _ ok.2
    have drop := ok.1.2
    cases key <;> simp [lower, atom, release, Code.needs] at drop ⊢ <;> grind
  | lend x y p ih =>
    intro e t ok
    simp only [valid,Bool.and_eq_true] at ok
    simpa [lower,atom,Code.needs] using ih _ _ ok.2
  | seq a b ih jh | branch _ a b ih jh =>
    intro e t ok
    simp only [valid,Bool.and_eq_true] at ok
    simp [lower, atom, Code.needs]
    grind
  | loop x p ih =>
    intro e t ok
    simp only [valid,Bool.and_eq_true] at ok
    simpa [lower,atom,Code.needs] using ih _ _ ok.2
  | _ => simp [valid,lower,atom,Code.needs]

theorem checked (ok : accepts host p = true) :
    Capability.check host (lower p) = some (layout p) :=
  Capability.checked.mpr ⟨E.Program.check_iff.mpr (balanced (f := Frame.start) ok),
    authorized (f := Frame.start) ok⟩

private theorem single {g : State} {i : Instr} (pass : Member f (.block [i]) g) :
    evalWith Table.step f.env f.table [i] = some (g.env,g.table) := by
  obtain ⟨q,h⟩ := pass
  rw [build] at h
  obtain ⟨_,step,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact Frame.advance_iff.mp step

private theorem test_step {g : State} (pass : Member f (.block [.read x]) g) :
    (f.env x).isSome = true ∧ g = f := by
  have step := single pass
  cases h : f.env x with
  | none => simp [evalWith,Owner.lower,resolve,h] at step
  | some s =>
    have bound := Option.isSome_iff_exists.mpr ⟨_,h⟩
    exact ⟨rfl,Option.some.inj ((Frame.advance_iff.mpr step).symm.trans (read_ok bound))⟩

-- 反向核对。片段内没有永久外传，故顺序后半段可沿用前半段的入口。
theorem valid_of_member {g : State} (pass : Member f (lower p).resources g)
    (caps : Capability.within (lower p) host = true) :
    valid f.env f.table.live host p = true := by
  induction p generalizing f g with
  | skip => rfl
  | invoke k => simpa [Capability.within,lower,Code.needs,valid] using caps
  | read => exact (test_step pass).1
  | write x n =>
    have step := single (i := .write x n) pass
    cases h : f.env x <;> simp [valid,evalWith,Owner.lower,resolve,h] at step ⊢
  | seq a b ih jh =>
    obtain ⟨mid,⟨q,first⟩,rest⟩ := seq_iff.mp pass
    simp only [Capability.within,lower,Code.needs,List.all_append,Bool.and_eq_true] at caps
    have left := ih ⟨q,first⟩ caps.1
    have eq : mid = f := congrArg Prod.fst (Option.some.inj (first.symm.trans (balanced left)))
    subst mid
    simp [valid,left,jh rest caps.2]
  | branch x a b ih jh =>
    obtain ⟨mid,guard,branches⟩ := seq_iff.mp pass
    obtain ⟨bound,rfl⟩ := test_step guard
    obtain ⟨l,r⟩ := branch_iff.mp branches
    simp [Capability.within,lower,atom,Code.needs] at caps
    simp [valid,bound,ih l (Capability.within_iff.mpr caps.1),jh r (Capability.within_iff.mpr caps.2)]
  | loop x body ih =>
    obtain ⟨mid,guard,rest⟩ := seq_iff.mp pass
    obtain ⟨bound,rfl⟩ := test_step guard
    obtain ⟨_,inside,_⟩ := seq_iff.mp (loop_iff.mp rest).2
    simp [Capability.within,lower,atom,Code.needs] at caps
    simp [valid,bound,ih inside (Capability.within_iff.mpr caps)]
  | lend x y body ih =>
    obtain ⟨mid,first,rest⟩ := seq_iff.mp pass
    obtain ⟨_,inside,_⟩ := seq_iff.mp rest
    have step := single first
    cases h : f.env x with
    | none => simp [evalWith,Owner.lower,resolve,h] at step
    | some z =>
      cases dst : f.env y with
      | some w => simp [evalWith,Owner.lower,resolve,h,dst] at step
      | none =>
        rw [move_unchanged _ _ h dst] at step
        obtain ⟨names,t⟩ := Prod.mk.inj (Option.some.inj step)
        simp [Capability.within,lower,atom,Code.needs] at caps
        simp [valid,h,dst,names,t,ih inside (Capability.within_iff.mpr caps)]
  | scope x s n key body ih =>
    obtain ⟨mid,first,rest⟩ := seq_iff.mp pass
    obtain ⟨_,inside,_⟩ := seq_iff.mp rest
    have step := single first
    cases fresh : f.env x with
    | some z => simp [evalWith,Owner.lower,resolve,fresh] at step
    | none =>
      cases vacant : f.table.live s with
      | true => simp [evalWith,Owner.lower,resolve,fresh,execute,Table.step,vacant] at step
      | false =>
        obtain ⟨u,entry,names,t,_⟩ := scope_steps fresh vacant n
        have eq := Option.some.inj ((Frame.advance_iff.mpr step).symm.trans entry)
        subst mid
        have both : Capability.within (lower body) host = true ∧
            key.toList.all (host.contains ·) = true := by
          cases key <;> simpa [Capability.within,lower,atom,release,Code.needs] using caps
        have bodyOK := ih inside both.1
        rw [names,t] at bodyOK
        simp only [valid,fresh,vacant,both.2,bodyOK]; rfl

theorem accepts_iff : accepts host p = true ↔
    (Capability.check host (lower p)).isSome = true := by
  refine ⟨fun ok => Option.isSome_iff_exists.mpr ⟨_,checked ok⟩,fun pass => ?_⟩
  obtain ⟨member,cap⟩ := Capability.accepts.mp pass
  exact valid_of_member member cap

-- E 的 core 接收整个闭合的资源投影。显式请求仍由上面的带授权入口核对。
theorem checked_core {code : Code} {plan : Plan} (ok : Capability.check host code = some plan) :
    ∃ tree, E.check host (.part (.core code.resources)) = some (tree,plan) :=
  E.core_iff.mpr (Capability.checked.mp ok).1

theorem accepts_core (ok : accepts host p = true) :
    ∃ tree, E.check host (.part (.core (lower p).resources)) = some (tree,layout p) :=
  checked_core (checked ok)
end

-- 源码独立给出整槽事件与能力请求。条件值抽象掉，循环可以走任意有限轮。
-- 这里不调用 lower、layout、E.build，也不要求程序先通过检查。
inductive Run : Stmt → List Instr → List Key → Prop where
  | skip : Run .skip [] []
  | read : Run (.read x) [.read x] []
  | write : Run (.write x n) [.write x n] []
  | invoke : Run (.invoke k) [] [k]
  | scope : Run body xs ks → Run (.scope x s n key body)
      (.create x s n :: (xs ++ [.free x])) (ks ++ key.toList)
  | lend : Run body xs ks → Run (.lend x y body)
      (.move x y :: (xs ++ [.move y x])) ks
  | seq : Run a xs ks → Run b ys js → Run (.seq a b) (xs ++ ys) (ks ++ js)
  | left : Run a xs ks → Run (.branch x a b) (.read x :: xs) ks
  | right : Run b xs ks → Run (.branch x a b) (.read x :: xs) ks
  | stop : Run (.loop x body) [.read x] []
  | again : Run body xs ks → Run (.loop x body) ys js →
      Run (.loop x body) (.read x :: (xs ++ ys)) (ks ++ js)

variable {xs ys : List Instr} {ks : List Key} {x : Name}

-- 取一次有限的控制选择，排除因 Run 根本无实例而空真。
-- 测试值被抽象掉，此结论不保证具体程序终止。
theorem has_trace (a : Stmt) : ∃ ops keys, Run a ops keys := by
  induction a with
  | skip => exact ⟨_,_,.skip⟩
  | read => exact ⟨_,_,.read⟩
  | write => exact ⟨_,_,.write⟩
  | invoke => exact ⟨_,_,.invoke⟩
  | scope _ _ _ _ _ ih =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨_,_,.scope h⟩
  | lend _ _ _ ih =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨_,_,.lend h⟩
  | seq _ _ ih jh =>
    obtain ⟨_,_,l⟩ := ih
    obtain ⟨_,_,r⟩ := jh
    exact ⟨_,_,.seq l r⟩
  | branch _ _ _ ih _ =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨_,_,.left h⟩
  | loop => exact ⟨_,_,.stop⟩

theorem drop_trace (x : Name) (key : Option Key) :
    Trace (release x key) (dropPlan x key) [.free x] key.toList true := by
  cases key with
  | none => exact .resource .done
  | some k => exact .next .issued (.resource .done)

-- 再走一轮时，递归执行的首次判断正好是本轮末尾的那次读。
private theorem next_iteration {js : List Key}
    (body : Trace (lower p) (layout p) xs ks true)
    (rest : Trace (lower (.loop x p)) (layout (.loop x p)) ys js true) :
    Trace (lower (.loop x p)) (layout (.loop x p)) (.read x :: (xs ++ ys)) (ks ++ js) true := by
  simp only [lower,layout,atom] at rest ⊢
  cases rest with
  | next guard tail =>
    cases guard with
    | resource seen =>
      cases seen
      simpa [List.append_assoc] using
        (Trace.next (Trace.resource (p := Program.block [.read x]) (Observe.done (xs := [.read x])))
          (Trace.again (Trace.next body
            (Trace.resource (p := Program.block [.read x]) (Observe.done (xs := [.read x])))) tail))

theorem coverage (run : Run p xs ks) : Trace (lower p) (layout p) xs ks true := by
  induction run with
  | skip | read | write => exact .resource .done
  | invoke => exact .issued
  | scope _ ih => exact .next (.resource .done) (.next ih (drop_trace _ _))
  | lend _ ih =>
    simp only [lower,layout,atom]
    refine .next (.resource .done) ?_
    simpa using Trace.next ih (Trace.resource (p := Program.block [.move _ _]) .done)
  | seq _ _ ih jh => exact .next ih jh
  | left _ ih => exact .next (.resource .done) (.left ih)
  | right _ ih => exact .next (.resource .done) (.right ih)
  | stop => exact .next (.resource .done) .stop
  | again _ _ ih jh => exact next_iteration ih jh

theorem safe_prefix (ok : accepts host p = true) (run : Run p xs ks) (pre : ys <+: xs) :
    (∀ k ∈ ks, k ∈ host) ∧
    Owner.SafeRun ys :=
  Capability.safe_prefix (checked ok) (coverage run) pre

theorem closed (ok : accepts host p = true) (run : Run p xs ks) :
    (∀ k ∈ ks, k ∈ host) ∧
    Owner.ClosedRun xs :=
  Capability.closed (checked ok) (coverage run)

end SHITalgebra.L1
