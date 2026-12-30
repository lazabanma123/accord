import Accord.Proof.ActiveSound
import Accord.Proof.CallFault
import Accord.Proof.ClosureEnter
import Accord.Proof.MemoryExact

/-! 从真实中断起逐层穿过直接调用和动态应用。两种入口都只从真实执行取得
    子帧。到达正常出口后，归还与清理都不会产生新的错误。 -/
namespace Accord.Run.Entry
open Acceptance

namespace Memory

/-- 对已到达的整槽动作列出可能阻止它的条件。其他指令保留原有边界。
    同时触发多项时不规定诊断次序。 -/
def Blocked (names : List Nat) (f : Frame) : Op → Prop
  | .mem (.create x slot _) _ => ¬Scalar f ∨ ¬Room f x ∨ f.heap.data slot ≠ none
  | .mem (.read x) _ => x ∈ names ∧ x ∈ f.vacant
  | .mem (.write x _) _ => (x ∈ names ∧ x ∈ f.vacant) ∨ ¬Scalar f ∨ ¬Idle f x false
  | .mem (.move x _) _ => ¬Idle f x true
  | .mem (.free x) _ => ¬Idle f x false ∨ ¬CleanupFits f x
  | .vacant .. => False
  | .fresh x .. | .acquire x .. => ¬Scalar f ∨ ¬Room f x
  | .duplicate x y .. => x ∉ f.vacant ∧ ¬Room f y
  | _ => True

theorem blocked_iff {op : Op} {names : List Nat} {f : Frame}
    (atSite : Active.Listed names f op) :
    Blocked names f op ↔ ¬Ready f op := by
  cases op
  case' mem i _ => cases i
  all_goals
    first | exact Iff.rfl | simp only [Blocked,Ready,Eligible] <;> try trivial
  all_goals
    simp only [Active.Listed,Active.reads,Active.access,Presence.roots,Presence.containers,
      Option.toList_some,List.singleton_append,List.mem_singleton] at atSite
    grind

end Memory

section Progress

variable {table : Active.Table} {code : CheckedProcedures}
    {n d : Nat} {p q : Procedure} {s f : Frame} {err : String}
    {t : Token} {args : List Input.Arg} {fields : Option ReturnCheck.Fields}
    {target : Option Nat} {slots : List Nat}

theorem supported (valid : Active.Valid table code.items) (depth : d ≤ 128)
    (h : Access.Verified code n d p s) (inputs : Active.Bound table (table.start p.name) s)
    (site : Before code.items d p.code s (.invoke t args target fields slots) f)
    (pick : code.items.find? (·.name == t.text) = some q) :
    Active.Covers table q.name args f := by
  have same := Array.find?_some pick
  rw [show q.name = t.text from beq_iff_eq.mp same]
  exact (Active.before valid depth h inputs site).1

/-- 单个结果既可直接按出口的有效分支检查，也可以反查来源。
    两者都只用真实执行已经取得的证据。 -/
theorem active_exit {caller child done cross label}
    (valid : Active.Valid table code.items) (room : d < 128)
    (cover : Active.Covers table q.name args f)
    (entry : enter f args cross = .ok (caller,child))
    (proof : Access.Verified code n (d+1) q (stamp child label))
    (ok : executeCode code.items (d+1) q.code (stamp child label) = .ok done)
    (bad : Obstacle done q.output err) : False := by
  rcases (Active.provisions valid proof.member).1 with clear|⟨pass,absent⟩
  · have live := (Active.delivered valid (budget := 128-d) (by omega) proof
      (cover entry label)
      (Access.enter_shape (b := child) entry).2.2 ok (by omega)).1.2
    cases bad with
    | inactive i mem hit => exact clear i (live mem) hit
  obtain ⟨i,m,x,hit,heap,wanted,gap⟩ := Activation.missing pass entry proof ok bad
  exact absent (i+1) wanted (cover.hole entry hit heap gap)

/-- 在已经到达的调用位置，子程序完成后一定能归还。 -/
theorem direct_return {pre caller child done}
    (valid : Active.Valid table code.items) (depth : d < 128)
    (h : Access.Verified code (n+1) d p s) (inputs : Active.Bound table (table.start p.name) s)
    (site : Before code.items d p.code s (.invoke t args target fields slots) f)
    (next : ExecutionPrefix p.code (pre ++ [.invoke t args target fields slots]))
    (walk : Walk code.items d (Access.Verified code n (d+1)) s s pre f)
    (pick : code.items.find? (·.name == t.text) = some q)
    (entry : enter f args (Cross q args fields) = .ok (caller,child))
    (proof : Access.Verified code n (d+1) q (stamp child s!"Call {q.name}"))
    (ok : executeCode code.items (d+1) q.code (stamp child s!"Call {q.name}") = .ok done) :
    ∃ g, back q caller args target fields done = .ok g := by
  have cover := supported valid (by omega) h inputs site pick
  cases out : back q caller args target fields done with
  | ok g => exact ⟨g,rfl⟩
  | error e =>
    have bad := (handover h next walk pick entry proof ok out).2.2.2.1
    exact False.elim (active_exit valid depth cover entry proof ok bad)

/-- 对单个已到达的整槽原语，没有假定程序或当前指令执行成功。 -/
theorem slot_failure_iff {op pre}
    (valid : Active.Valid table code.items) (depth : d ≤ 128)
    (h : Access.Verified code (n+1) d p s) (inputs : Active.Bound table (table.start p.name) s)
    (site : Before code.items d p.code s op f) (next : ExecutionPrefix p.code (pre ++ [op]))
    (walk : Walk code.items d (Access.Verified code n (d+1)) s s pre f)
    (whole : Memory.Whole op) :
    (∃ e, step code.items d f op = .error e) ↔
      Memory.Blocked (Active.report table p).unresolved f op := by
  have seen := (Active.before valid depth h inputs site).2
  exact (Memory.fails_iff h next walk whole).trans (Memory.blocked_iff seen).symm

/-- 名字没有列入本过程的待查清单时，抵达 read 就一定能读取。
    不假设调用成功、资源列已激活或其他过程的待查清单也为空。 -/
theorem read_progress {x label pre}
    (valid : Active.Valid table code.items) (depth : d ≤ 128)
    (h : Access.Verified code (n+1) d p s) (inputs : Active.Bound table (table.start p.name) s)
    (site : Before code.items d p.code s (.mem (.read x) label) f)
    (next : ExecutionPrefix p.code (pre ++ [.mem (.read x) label]))
    (walk : Walk code.items d (Access.Verified code n (d+1)) s s pre f)
    (clear : x ∉ (Active.report table p).unresolved) :
    ∃ g, step code.items d f (.mem (.read x) label) = .ok g := by
  have seen := (Active.before valid depth h inputs site).2
  exact Memory.progress h next walk (show x ∉ f.vacant from fun m => clear (seen (.head _) m))

/-- 写入还要提供标量，且未完成的任务不能占用该槽。 -/
theorem write_progress {x v label pre}
    (valid : Active.Valid table code.items) (depth : d ≤ 128)
    (h : Access.Verified code (n+1) d p s) (inputs : Active.Bound table (table.start p.name) s)
    (site : Before code.items d p.code s (.mem (.write x v) label) f)
    (next : ExecutionPrefix p.code (pre ++ [.mem (.write x v) label]))
    (walk : Walk code.items d (Access.Verified code n (d+1)) s s pre f)
    (clear : x ∉ (Active.report table p).unresolved)
    (scalar : Memory.Scalar f) (idle : Memory.Idle f x false) :
    ∃ g, step code.items d f (.mem (.write x v) label) = .ok g := by
  have seen := (Active.before valid depth h inputs site).2
  exact Memory.progress h next walk ⟨fun m => clear (seen (.head _) m),scalar,idle⟩

def callOp : Op → Bool
  | .invoke .. | .apply .. | .function .. | .worker .. => true
  | _ => false

end Progress

/-- 终点可以是预算、条件或其他指令。直接调用只有深度限制，
    或实际进入下一层并原样传回同一个错误。 -/
inductive Chain (table : Active.Table) (code : CheckedProcedures) (err : String) : Nat → Procedure → Frame → Prop where
  | test : (err = "内部错误：缺少操作数" ∨ err = "内部错误：需要标量") → Chain table code err d p s
  | limit : err = "LIMIT: 超出解释步数" → Chain table code err d p s
  | localOp {p : Procedure} : ¬callOp op →
      Memory.Blocked (Active.report table p).unresolved f op →
      Active.Listed (Active.report table p).unresolved f op → Before code.items d p.code s op f →
      Access.Verified code (n+1) d p s →
      Paired code.items d (Access.Verified code n (d+1)) s f pre ys →
      ExecutionPrefix p.code (pre ++ [op]) → Route code.items d (Access.Verified code n (d+1)) f op →
      step code.items d f op = .error err → Chain table code err d p s
  | refused {p : Procedure} : Before code.items d p.code s (.apply t k) f →
      Closure.Refused code.items f d t k err → Chain table code err d p s
  | applied {p q : Procedure} : d < 128 → Before code.items d p.code s (.apply t k) f →
      Route.Loaded f caller k name args →
      code.items.find? (·.name == name) = some q → args.length = q.arity →
      Route.spread caller args q.arity = .ok (start,ix) →
      Routed code.items d f (.apply t k) q start (restore caller) →
      executeCode code.items (d+1) q.code start = .error err →
      Chain table code err (d+1) q start → Chain table code err d p s
  | depth {p : Procedure} {t : Token} : 128 ≤ d → err = t.error "LIMIT: 调用过深" →
      Before code.items d p.code s (.invoke t args target fields slots) f → Chain table code err d p s
  | call {p q : Procedure} : d < 128 → Before code.items d p.code s (.invoke t args target fields slots) f →
      code.items.find? (·.name == t.text) = some q →
      enter f args (Cross q args fields) = .ok (caller,child) →
      Routed code.items d f (.invoke t args target fields slots) q
        (stamp child s!"Call {q.name}") (back q caller args target fields) →
      executeCode code.items (d+1) q.code (stamp child s!"Call {q.name}") = .error err →
      Chain table code err (d+1) q (stamp child s!"Call {q.name}") → Chain table code err d p s

variable {table : Active.Table} {code : CheckedProcedures}
    {n d : Nat} {p q : Procedure} {s f : Frame} {err : String}
    {t : Token} {args : List Input.Arg} {fields : Option ReturnCheck.Fields}
    {target : Option Nat} {slots : List Nat}

theorem chain (valid : Active.Valid table code.items) (depth : d ≤ 128)
    (inputs : Active.Bound table (table.start p.name) s) (failure : Located code err n d p s) :
    Chain table code err d p s := by
  induction n generalizing d p s with
  | zero => rw [Located] at failure; contradiction
  | succ n ih =>
    rw [Located] at failure
    obtain ⟨proof,_,f,pre,ys,_,paired,source,why⟩ := failure
    rcases why with clock|test|limit|⟨op,pre,enough,r,bad,site,cause⟩
    · unfold tick at clock
      split at clock <;> cases clock
      exact .limit rfl
    · apply Chain.test
      cases ss : f.stack with
      | nil => simp [popCond,popInt,pop,ss] at test; cases test; exact .inl rfl
      | cons head tail =>
        cases head <;> simp [popCond,popInt,pop,ss] at test <;> cases test <;> exact .inr rfl
    · exact .limit limit
    by_cases full : callOp op
    case neg =>
      have seen := (Active.before valid depth proof inputs site).2
      refine .localOp full ((Memory.blocked_iff seen).mpr ?_) seen site proof paired pre r bad
      intro ready
      obtain ⟨_,ok⟩ := Memory.progress proof pre paired.walk ready
      rw [ok] at bad; contradiction
    cases op <;> try contradiction
    case function name count =>
      obtain ⟨_,ok⟩ := Closure.captured (ps := code.items) (d := d) (f := f)
        (name := name) (n := count) enough
      rw [ok] at bad; contradiction
    case apply t k =>
      cases r with
      | basic no => contradiction
      | partialApp _ _ _ _ save =>
        unfold step at bad
        rw [save] at bad; contradiction
      | refused e reject =>
        unfold step at bad
        rw [reject] at bad; cases bad
        exact .refused site (Closure.refused source paired.walk.last enough reject)
      | @apply _ _ q name caller start pick room load empty called child _ =>
        obtain ⟨args,ix,popped,len,fill⟩ := load
        have same := valid.entry q (Array.mem_of_find?_eq_some pick) (by
          rw [show q.name = name from by simpa using Array.find?_some pick]
          exact (Origin.Sourced.loaded source popped).1.checked)
        unfold step at bad
        rw [called] at bad
        cases body : executeCode code.items (d+1) q.code start with
        | error error =>
          rw [body] at bad; cases bad
          exact .applied room site popped pick len fill called body
            (ih room ⟨Active.empty_start same empty.2,StoredShape.Trees.closure fill⟩ (locate child body))
        | ok done =>
          obtain ⟨_,v,ok⟩ := Closure.completed source popped pick fill child body
          rw [body] at bad
          change restore caller done = .error err at bad
          simp only [restore,ok] at bad
          contradiction
    case invoke =>
      rw [Cause] at cause
      rcases cause with ⟨deep,eq⟩|⟨room,q,caller,child,pick,entry,route,childProof,_,stage⟩
      · exact .depth deep eq site
      have allow := supported valid depth proof inputs site pick
      rcases stage with ⟨error,sub⟩|⟨done,ok,_,_,_,badReturn,_⟩
      · exact .call room site pick entry route error
          (ih (by omega) (allow entry _) sub)
      exact False.elim (active_exit valid room allow entry childProof ok badReturn)

/-- 已检查源码的失败分类。入口和返回行已在构造可执行程序时复核。
    失败的子程序没有清理成功的前提。 -/
theorem runSource_chain {src : SourceText} {trace fuel limit target limits grants}
    {program : Executable} (checked : checkProgram src target limits grants = .ok program)
    (failed : runSource src trace fuel limit target limits grants = .error err) :
    let ps := program.code.items
    let start := initial trace fuel limit program.grants
    ∃ main, ps.find? (·.name == "main") = some main ∧
      ((executeCode ps 1 main.code start = .error err ∧ Chain (Active.infer ps) program.code err 1 main start) ∨
        ∃ t, executeCode ps 1 main.code start = .ok t ∧ EmptyStore t ∧ FinalFault t limit err) := by
  obtain ⟨_,main,pick,reason⟩ := runSource_located checked failed
  refine ⟨main,pick,?_⟩
  rcases reason with stopped|⟨t,ok,_,rest⟩
  · have valid := Active.from_check program.safety.active
    have same := valid.entry main (Array.mem_of_find?_eq_some pick) (by simp [PortScan.usesEmpty,Array.find?_some pick])
    have cause := chain valid (by decide) ⟨Active.empty_start same rfl,StoredShape.Trees.empty rfl⟩ stopped
    rw [Located] at stopped
    exact .inl ⟨stopped.2.1,cause⟩
  exact .inr ⟨t,ok,rest⟩

end Accord.Run.Entry
