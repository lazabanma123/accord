import Accord.Proof.Acceptance

/-! 解释器失败时，只观察当前帧内已成功完成的操作。保留失败原因，
    不把失败操作（尤其是子调用）的效果或未执行的清理算进前缀。 -/
namespace Accord.Drive

variable {σ : Type} (tick : σ → Check σ) (popCond : σ → Check (Bool × σ))
  (step : σ → Op → Check σ)

/-- 块的下一条操作确实因扣费或执行而失败。xs 可以恰好为空，但不能任意截短。 -/
def BlockFailure (ops : List Op) (s : σ) (xs : List Op) (err : String) : Prop :=
  ∃ op tail m, ops = xs ++ op :: tail ∧ runOps tick step xs s = .ok m ∧
    (do step (← tick m) op) = .error err

/-- true 从节点入口观察，false 从入口扣费后观察。只有循环回边直接回到后者。
    n 与驱动的递归预算相同。顺序前段和已完成的循环体还要给出真实出口。 -/
inductive Failure : Bool → Nat → Code → σ → List Op → String → Prop where
  | tickFail : tick s = .error e → Failure true n p s [] e
  | enter : tick s = .ok x → Failure false n p x xs e → Failure true n p s xs e
  | limit : Failure false 0 p s [] "LIMIT: 超出解释步数"
  | block : BlockFailure tick step ops s xs e → Failure false (n+1) (.block ops) s xs e
  | first : Failure true n a s xs e → Failure false (n+1) (.seq a b) s xs e
  | next : run tick popCond step n a s = .ok (m,none) →
      Trace tick popCond step a s m xs none → Failure true n b m ys e →
      Failure false (n+1) (.seq a b) s (xs ++ ys) e
  | pop : popCond s = .error e → Failure false (n+1) (.branch a b) s [] e
  | branch : popCond s = .ok (c,x) → Failure true n (if c then a else b) x xs e →
      Failure false (n+1) (.branch a b) s xs e
  | testTick : tick s = .error e → Failure false (n+1) (.loop test b) s [] e
  | testOps : tick s = .ok x → BlockFailure tick step test x xs e →
      Failure false (n+1) (.loop test b) s xs e
  | testPop : tick s = .ok x → runOps tick step test x = .ok m → popCond m = .error e →
      Failure false (n+1) (.loop test b) s test e
  | body : testCond tick popCond step test s = .ok (true,x) → Failure true n b x xs e →
      Failure false (n+1) (.loop test b) s (test ++ xs) e
  | again : testCond tick popCond step test s = .ok (true,x) →
      run tick popCond step n b x = .ok (m,d) → Trace tick popCond step b x m xs d →
      (d = none ∨ d = some .again) → Failure false n (.loop test b) m ys e →
      Failure false (n+1) (.loop test b) s ((test ++ xs) ++ ys) e

variable {tick popCond step}

private theorem emptyPrefix (p : Code) : ExecutionPrefix p [] := by
  induction p with
  | block => exact .block List.nil_prefix
  | exit => exact .exit
  | seq _ _ left _ => exact .first left
  | branch _ _ left _ => exact .left left
  | loop => exact .test List.nil_prefix

theorem Failure.path {start n p s xs e} (failed : Failure tick popCond step start n p s xs e) :
    ExecutionPrefix p xs := by
  induction failed with
  | tickFail | limit | pop | testTick => exact emptyPrefix _
  | enter _ _ ih => exact ih
  | block h | testOps _ h =>
    obtain ⟨op,tail,_,rfl,_⟩ := h
    first | exact .block (List.prefix_append _ _) | exact .test (List.prefix_append _ _)
  | first _ ih => exact .first ih
  | next _ trace _ ih =>
    obtain ⟨_,_,visit⟩ := trace
    exact .next visit.path ih
  | branch choose _ ih =>
    split at ih
    · exact .left ih
    · exact .right ih
  | testPop => exact .test (List.prefix_refl _)
  | body _ _ ih => exact .body ih
  | again _ _ trace back _ ih =>
    obtain ⟨_,_,visit⟩ := trace
    exact .again back visit.path ih

private theorem bind_ok {α β : Type} (x : α) (k : α → Check β) :
    (Except.ok x >>= k) = k x := rfl

theorem BlockFailure.failed {ops s xs e} (cut : BlockFailure tick step ops s xs e) :
    runOps tick step ops s = .error e := by
  obtain ⟨op,tail,m,rfl,ran,bad⟩ := cut
  unfold runOps at ran ⊢
  rw [List.foldlM_append,ran]
  rw [bind_ok]
  rw [List.foldlM_cons,bad]
  rfl

/-- 每份中断证书都能反推相同预算、入口和错误的驱动结果。 -/
theorem Failure.failed {start n p s xs e} (cut : Failure tick popCond step start n p s xs e) :
    (if start then run tick popCond step n p s else go tick popCond step n p s) = .error e := by
  induction cut with
  | tickFail bad => simp only [↓reduceIte,run,bad]; rfl
  | enter enter _ ih => simp only [↓reduceIte,run,enter]; exact ih
  | limit => simp [go]
  | block bad => simp [go,bad.failed]; rfl
  | first _ ih =>
    simp only [Bool.false_eq_true,↓reduceIte,go,← bind_assoc]
    simp only [↓reduceIte,run] at ih
    rw [ih]
    rfl
  | next ran _ _ ih =>
    simp only [Bool.false_eq_true,↓reduceIte,go,← bind_assoc]
    unfold run at ran
    rw [ran]
    exact ih
  | pop bad => simp [go,bad]; rfl
  | branch choose _ ih => simp only [Bool.false_eq_true,↓reduceIte,go,choose]; exact ih
  | testTick bad => simp [go,testCond,bad]; rfl
  | testOps enter bad =>
    simp only [Bool.false_eq_true,↓reduceIte,go,testCond,enter,bind_ok,bad.failed]; rfl
  | testPop enter ran bad =>
    simp only [Bool.false_eq_true,↓reduceIte,go,testCond,enter,bind_ok,ran,bad]; rfl
  | body choose _ ih =>
    simp only [Bool.false_eq_true,↓reduceIte,go,choose,bind_ok,← bind_assoc]
    simp only [↓reduceIte,run] at ih
    rw [ih]
    rfl
  | again choose ran _ back _ ih =>
    simp only [Bool.false_eq_true,↓reduceIte,go,choose,bind_ok,← bind_assoc]
    unfold run at ran
    rw [ran]
    rcases back with rfl | rfl <;> exact ih

private theorem Visit.unique {p s a xs i b ys j}
    (u : Visit tick popCond step p s a xs i) (v : Visit tick popCond step p s b ys j) :
    a = b ∧ xs = ys ∧ i = j := by
  induction u generalizing b ys j <;> cases v <;> grind

private theorem BlockFailure.unique {ops s xs ys e}
    (u : BlockFailure tick step ops s xs e) (v : BlockFailure tick step ops s ys e) :
    xs = ys := by
  induction ops generalizing xs ys s with
  | nil => obtain ⟨_,_,_,h,_⟩ := u; simp at h
  | cons op ops ih =>
    cases ran : (do step (← tick s) op) with
    | error =>
      have nil {zs} (cut : BlockFailure tick step (op :: ops) s zs e) : zs = [] := by
        obtain ⟨_,_,_,eq,done,_⟩ := cut
        cases zs with
        | nil => rfl
        | cons =>
          cases eq
          unfold runOps at done
          rw [List.foldlM_cons,ran] at done
          contradiction
      exact (nil u).trans (nil v).symm
    | ok m =>
      have tail {zs} (cut : BlockFailure tick step (op :: ops) s zs e) :
          ∃ ws, zs = op :: ws ∧ BlockFailure tick step ops m ws e := by
        obtain ⟨i,rest,last,eq,done,bad⟩ := cut
        cases zs with
        | nil => cases eq; cases done; rw [ran] at bad; contradiction
        | cons z zs =>
          cases eq
          unfold runOps at done
          rw [List.foldlM_cons,ran] at done
          exact ⟨zs,rfl,i,rest,last,rfl,done,bad⟩
      obtain ⟨_,rfl,a⟩ := tail u
      obtain ⟨_,rfl,b⟩ := tail v
      rw [ih a b]

private theorem Trace.unique {p s a xs i ys}
    (u : Trace tick popCond step p s a xs i) (v : Trace tick popCond step p s a ys i) :
    xs = ys := by
  obtain ⟨x,paid,visit⟩ := u
  obtain ⟨y,paid',other⟩ := v
  rw [paid] at paid'
  cases paid'
  exact (visit.unique other).2.1

private theorem entryFailed {n p s xs e}
    (u : Failure tick popCond step true n p s xs e) :
    run tick popCond step n p s = .error e := u.failed

private theorem testReached {test s c x}
    (ok : testCond tick popCond step test s = .ok (c,x)) :
    ∃ y m, tick s = .ok y ∧ runOps tick step test y = .ok m ∧ popCond m = .ok (c,x) := by
  unfold testCond at ok
  cases h : tick s with
  | error => rw [h] at ok; contradiction
  | ok y =>
    rw [h,bind_ok] at ok
    cases r : runOps tick step test y with
    | error => rw [r] at ok; contradiction
    | ok m => rw [r] at ok; exact ⟨y,m,rfl,r,ok⟩

/-- 固定入口状态、控制树、预算与错误时，失败证书给出的已完成操作序列唯一。 -/
theorem Failure.unique {start n p s xs ys e}
    (u : Failure tick popCond step start n p s xs e)
    (v : Failure tick popCond step start n p s ys e) : xs = ys := by
  induction u generalizing ys <;> cases v <;>
    grind [Trace.unique, BlockFailure.unique, → BlockFailure.failed, → entryFailed, → testReached]

private theorem bindFail {α β : Type} {m : Check α} {f : α → Check β} {e}
    (hit : (m >>= f) = .error e) : m = .error e ∨ ∃ x, m = .ok x ∧ f x = .error e := by
  cases m with
  | error => exact .inl (by cases hit; rfl)
  | ok x => exact .inr ⟨x,rfl,hit⟩

private theorem block_failure {ops s e} (hit : runOps tick step ops s = .error e) :
    ∃ xs, BlockFailure tick step ops s xs e := by
  induction ops generalizing s with
  | nil => contradiction
  | cons op ops ih =>
    unfold runOps at hit
    rw [List.foldlM_cons] at hit
    rcases bindFail hit with bad | ⟨m,done,more⟩
    · exact ⟨[],op,ops,s,rfl,rfl,bad⟩
    obtain ⟨xs,op',tail,last,rfl,ran,bad⟩ := ih more
    refine ⟨op :: xs,op',tail,last,rfl,?_,bad⟩
    unfold runOps
    rw [List.foldlM_cons,done]
    exact ran

private theorem entry_failure {n p s e}
    (ih : ∀ {p s}, go tick popCond step n p s = .error e →
      ∃ xs, Failure tick popCond step false n p s xs e)
    (hit : run tick popCond step n p s = .error e) :
    ∃ xs, Failure tick popCond step true n p s xs e := by
  rcases bindFail hit with bad | ⟨x,enter,more⟩
  · exact ⟨[],.tickFail bad⟩
  obtain ⟨_,cut⟩ := ih more
  exact ⟨_,.enter enter cut⟩

private theorem go_failure {n p s e} (hit : go tick popCond step n p s = .error e) :
    ∃ xs, Failure tick popCond step false n p s xs e := by
  induction n generalizing p s with
  | zero => rw [go] at hit; cases hit; exact ⟨[],.limit⟩
  | succ n ih =>
    cases p with
    | exit => rw [go] at hit; contradiction
    | block ops =>
      rw [go] at hit
      rcases bindFail hit with bad | ⟨_,_,bad⟩
      · obtain ⟨_,cut⟩ := block_failure bad
        exact ⟨_,.block cut⟩
      · contradiction
    | seq a b =>
      rw [go,← bind_assoc] at hit
      rcases bindFail hit with bad | ⟨⟨m,out⟩,one,two⟩
      · obtain ⟨_,cut⟩ := entry_failure (p := a) (s := s) ih bad
        exact ⟨_,.first cut⟩
      cases out with
      | some => contradiction
      | none =>
        have ran : run tick popCond step n a s = .ok (m,none) := one
        obtain ⟨_,trace,_⟩ := sound ran
        obtain ⟨_,cut⟩ := entry_failure (p := b) (s := m) ih two
        exact ⟨_,.next ran trace cut⟩
    | branch a b =>
      rw [go] at hit
      rcases bindFail hit with bad | ⟨⟨c,x⟩,choose,more⟩
      · exact ⟨[],.pop bad⟩
      obtain ⟨_,cut⟩ := entry_failure (p := if c then a else b) (s := x) ih more
      exact ⟨_,.branch choose cut⟩
    | loop test b =>
      rw [go] at hit
      rcases bindFail hit with bad | ⟨⟨c,x⟩,choose,more⟩
      · rcases bindFail bad with lost | ⟨y,enter,rest⟩
        · exact ⟨[],.testTick lost⟩
        rcases bindFail rest with bad | ⟨m,ran,pop⟩
        · obtain ⟨_,cut⟩ := block_failure bad
          exact ⟨_,.testOps enter cut⟩
        · exact ⟨_,.testPop enter ran pop⟩
      cases c with
      | false => contradiction
      | true =>
        dsimp only [↓reduceIte] at more
        rw [← bind_assoc] at more
        rcases bindFail more with bad | ⟨⟨m,out⟩,ran,tail⟩
        · obtain ⟨_,cut⟩ := entry_failure (p := b) (s := x) ih bad
          exact ⟨_,.body choose cut⟩
        have body : run tick popCond step n b x = .ok (m,out) := ran
        obtain ⟨_,trace,_⟩ := sound body
        have back (dest : out = none ∨ out = some .again)
            (bad : go tick popCond step n (.loop test b) m = .error e) :
            ∃ xs, Failure tick popCond step false (n+1) (.loop test b) s xs e := by
          obtain ⟨_,cut⟩ := ih bad
          exact ⟨_,.again choose body trace dest cut⟩
        cases out with
        | none => exact back (.inl rfl) tail
        | some d =>
          cases d with
          | again => exact back (.inr rfl) tail
          | stop | returned => contradiction

theorem failure {n p s e} (hit : run tick popCond step n p s = .error e) :
    ∃ xs, Failure tick popCond step true n p s xs e :=
  entry_failure go_failure hit

end Accord.Drive

namespace Accord.Acceptance
open SHITalgebra Projection

/-- 在失败处停止当前帧，不要求回放后的资源已经清空。 -/
def Interrupted (ps : Array Procedure) (depth : Nat) (p : Procedure)
    (s : Run.Frame) (err : String) : Prop :=
  ∃ ops d ys,
    Drive.Failure Run.tick Run.popCond (step ps depth) true s.exec.fuel p.code s ops err ∧
    (∀ other, Drive.Failure Run.tick Run.popCond (step ps depth) true s.exec.fuel p.code s other err →
      other = ops) ∧
    ExecutionPrefix p.code ops ∧
    Replay.run {} (ops.flatMap Op.effects) = some (d,ys) ∧
    ys.map Replay.eraseHint = (ops.flatMap Op.effects).map Replay.eraseHint ∧
    Owner.SafeRun ys ∧ ∀ zs, zs <+: ys → Owner.SafeRun zs

/-- 从一次真实错误提取前缀。深度超限会在进入驱动前被拒绝。 -/
theorem executeCode_error_safe {code : CheckedProcedures} {p depth s err}
    (member : p ∈ code.items) (entered : depth ≤ 128)
    (failed : Run.executeCode code.items depth p.code s = .error err) :
    Interrupted code.items depth p s err := by
  unfold Run.executeCode at failed
  have budget : 129 - depth = 129 - (depth+1) + 1 := by omega
  rw [budget,Run.executeBudget] at failed
  change Run.executeFrame (step code.items depth) p.code s = .error err at failed
  unfold Run.executeFrame at failed
  cases hit : Drive.run Run.tick Run.popCond (step code.items depth) s.exec.fuel p.code s with
  | ok v => rw [hit] at failed; cases v; contradiction
  | error e =>
    rw [hit] at failed
    cases failed
    obtain ⟨ops,cut⟩ := Drive.failure hit
    obtain ⟨d,ys,replay,same,safe,allSafe⟩ := cut.path.safe (code.projected p member)
    exact ⟨ops,d,ys,cut,fun _ other => other.unique cut,cut.path,replay,same,safe,allSafe⟩

/-- 入口可能在找到 main 前失败，或在执行结束后才发现返回值、池或配额不合要求。
    只有第二个分支的执行失败会给出中断前缀。 -/
def FailedEntry (program : Executable) (traceEvents : Bool) (fuel : Nat)
    (heapLimit : Option Nat) (err : String) : Prop :=
  let ps := program.code.items
  let s := initial traceEvents fuel heapLimit program.grants
  (ps.find? (·.name == "main") = none ∧ err = "缺少 main") ∨
  ∃ p, ps.find? (·.name == "main") = some p ∧
    ((Run.executeCode ps 1 p.code s = .error err ∧ Interrupted ps 1 p s err) ∨
      ∃ f, Run.executeCode ps 1 p.code s = .ok f ∧ Certified ps 1 p s f)

theorem run_error_safe {program : Executable} {traceEvents fuel heapLimit err}
    (failed : program.run traceEvents fuel heapLimit = .error err) :
    FailedEntry program traceEvents fuel heapLimit err := by
  unfold Executable.run interpret at failed
  rw [program.authorized] at failed
  dsimp only [FailedEntry]
  cases found : program.code.items.find? (·.name == "main") with
  | none => rw [found] at failed; cases failed; exact .inl ⟨rfl,rfl⟩
  | some p =>
    rw [found] at failed
    have member := Array.mem_of_find?_eq_some found
    refine .inr ⟨p,rfl,?_⟩
    cases ran : Run.executeCode program.code.items 1 p.code
        (initial traceEvents fuel heapLimit program.grants) with
    | ok f => exact .inr ⟨f,rfl,executeCode_safe (code := program.code) member ran⟩
    | error e =>
      dsimp only at failed
      unfold initial at ran
      rw [ran] at failed
      cases failed
      exact .inl ⟨rfl,executeCode_error_safe (code := program.code) member (by decide) ran⟩

/-- 静态拒绝不产生执行证书。若已检查成功，使用同一份可执行程序和授权。 -/
theorem runSource_error_safe {src traceEvents fuel heapLimit target limits grants err}
    (failed : runSource src traceEvents fuel heapLimit target limits grants = .error err) :
    checkProgram src target limits grants = .error err ∨
    ∃ program, checkProgram src target limits grants = .ok program ∧
      program.run traceEvents fuel heapLimit = .error err ∧
      FailedEntry program traceEvents fuel heapLimit err := by
  unfold runSource at failed
  cases checked : checkProgram src target limits grants with
  | error => rw [checked] at failed; cases failed; exact .inl rfl
  | ok program =>
    rw [checked] at failed
    exact .inr ⟨program,rfl,failed,run_error_safe (program := program) failed⟩

-- 先创建根，再清理并返回。第 4 步完成创建，第 5 步才会释放。
private def allocate : List Op := [.push 0, .mem (.create 0 0 0) "heap"]
private def sample : Procedure :=
  { (default : Procedure) with
    name := "main"
    code := .seq (.block (allocate ++ [.mem (.free 0) "heap"])) (.exit .returned) }

private def stopped (ops : List Op) : Prop :=
  Drive.Failure Run.tick Run.popCond (step #[sample] 1) true 4 sample.code
    (initial false 4 none []) ops "LIMIT: 超出解释步数"

private theorem stopped_allocate : stopped allocate := by
  refine .enter (x := initial false 3 none []) rfl (.first (.enter
    (x := initial false 2 none []) rfl (.block ?_)))
  exact ⟨.mem (.free 0) "heap",[],_,rfl,rfl,rfl⟩

-- 相同错误下既不能退回空前缀，也不能补上尚未执行的释放。
example : sample.code.project.check = true ∧
    Run.executeCode #[sample] 1 sample.code (initial false 4 none []) = .error "LIMIT: 超出解释步数" ∧
    (∀ xs, stopped xs ↔ xs = allocate) ∧
    Owner.SafeRun (allocate.flatMap Op.effects) ∧ ¬Owner.ClosedRun (allocate.flatMap Op.effects) := by
  refine ⟨rfl,rfl,?_,Owner.safeRun_iff.mpr rfl,?_⟩
  · intro xs
    exact ⟨fun cut => Drive.Failure.unique cut stopped_allocate,fun eq => eq ▸ stopped_allocate⟩
  · rw [← E.Program.block_iff]
    intro h
    have bad : (E.Program.block (allocate.flatMap Op.effects)).check = none := rfl
    rw [bad] at h
    contradiction

#guard match Run.executeCode #[sample] 1 sample.code (initial true 6 none []) with
  | .ok f => f.exit == some .returned && f.exec.events == some #["C heap","F heap"]
  | .error _ => false

end Accord.Acceptance
