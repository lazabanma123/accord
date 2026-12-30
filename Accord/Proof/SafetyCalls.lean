import Accord.Proof.SafetyStep

/-! 调用者的指令和被调者的入口、退出。以实际发生的调用为准，
    将完整应用、部分应用、进入前的拒绝与子过程的中断分开。 -/
namespace Accord.Run.Safety
open Acceptance Entry

variable {program : Executable} {trace : Bool} {fuel : Nat} {limit : Option Nat}
    {p : Procedure} {root f g : Frame} {d : Nat} {op : Op} {err : String}
open NameBalance

/-- 当前调用通过查找、装参、授权后只有两条路径。子帧失败时原样返回错误。
    子帧成功时，实际的归还步骤必须成功。 -/
def Direct (program : Executable) (trace : Bool) (fuel : Nat) (limit : Option Nat)
    (d : Nat) (f : Frame) (t : Token) (args : List Input.Arg) (target : Option Nat)
    (fields : Option ReturnCheck.Fields) (slots : List Nat) : Prop :=
  let op := Op.invoke t args target fields slots
  let ps := program.code.items
  ∃ q caller child,
    let start := stamp child s!"Call {q.name}"
    let k := back q caller args target fields
    ps.find? (·.name == t.text) = some q ∧
    enter f args (Cross q args fields) = .ok (caller,child) ∧
    MixedInputs f child args (Cross q args fields) ∧
    Routed ps d f op q start k ∧ Entered program trace fuel limit (d+1) q start ∧
    Access.During program.code (128-d) (d+1) q start f args ∧
    (∀ err, step ps d f op = .error err ↔ executeCode ps (d+1) q.code start = .error err) ∧
    ∀ done, executeCode ps (d+1) q.code start = .ok done →
      Status caller done args q.output target fields ∧
      ∃ g landed, k done = .ok g ∧ step ps d f op = .ok g ∧
        leave caller done args q.output target fields = .ok landed ∧
        g = stamp landed s!"Return {q.name}" ∧ Return.Returned caller done landed args (Cross q args fields)

private theorem failure_iff {ps q start k}
    (call : Routed ps d f op q start k)
    (total : ∀ done, executeCode ps (d+1) q.code start = .ok done → ∃ g, k done = .ok g)
    (err : String) :
    step ps d f op = .error err ↔ executeCode ps (d+1) q.code start = .error err := by
  unfold step
  rw [call]
  cases eq : executeCode ps (d+1) q.code start with
  | error => rfl
  | ok done =>
    obtain ⟨_,ok⟩ := total done eq
    change k done = .error err ↔ _
    rw [ok]
    simp

theorem Entered.direct_call {t args target fields slots}
    (entered : Entered program trace fuel limit d p root)
    (here : Before program.code.items d p.code root (.invoke t args target fields slots) f)
    (room : d < 128) : Direct program trace fuel limit d f t args target fields slots := by
  have h := entered.checked
  obtain ⟨_,next,w,r,_⟩ := Before.verified_site h.verified here
  obtain ⟨_,enough⟩ := Before.arguments h.verified here
  cases r with
  | basic no => contradiction
  | refused _ reject =>
    obtain ⟨_,_,_,_,_,call⟩ := dispatch h.verified next w enough room
    exact False.elim (not_refused call reject)
  | @invoke _ _ _ _ _ q caller child pick _ modes entry mix call proof handoff =>
    obtain ⟨_,a,_,_,_,agree⟩ := at_action h.verified next w
    have shared := Access.during (t := t) (target := target) (slots := slots) (a := a) mix modes proof
      (by
        rintro i ⟨act,m,k,eq⟩
        exact reflects (agree i (List.mem_map.mpr ⟨(i,k),List.mem_filterMap.mpr ⟨act,m,eq⟩,rfl⟩)))
    have resume := fun done ok => direct_return (done := done) (Active.from_check program.safety.active)
      room h.verified h.inputs here next w pick entry proof ok
    refine ⟨q,caller,child,pick,entry,mix,call,.direct entered here pick entry call,
      shared,failure_iff call resume,?_⟩
    intro done ran
    obtain ⟨g,ok⟩ := resume done ran
    refine ⟨status h.verified next w pick entry proof ran,?_⟩
    obtain ⟨landed,left,eq,ret⟩ := handoff done g ran ok
    exact ⟨g,landed,ok,by unfold step; rw [call,ran]; exact ok,left,eq,ret⟩

/-- 应用一个值可能提前拒绝、继续保存捕获，或进入一个独立的调用帧。
    最后一种情况不假设子过程已经成功。 -/
inductive Application (program : Executable) (trace : Bool) (fuel : Nat) (limit : Option Nat)
    (d : Nat) (f : Frame) (t : Token) (count : Nat) : Prop where
  | blocked (why : String)
      (before : ∀ run, executeOp program.code.items d run f (.apply t count) = .error why)
      (reason : Closure.Refused program.code.items f d t count why)
  | saved (name : String) (args : List Value) (caller : Frame)
      (load : Route.Loaded f caller count name args)
      (save : ∀ run, executeOp program.code.items d run f (.apply t count) =
        .ok {caller with stack := .closure name args :: caller.stack})
  | called (q : Procedure) (name : String) (caller start : Frame)
      (args : List Value) (ix : Std.Legacy.Range)
      (load : Route.Loaded f caller count name args)
      (pick : program.code.items.find? (·.name == name) = some q)
      (len : args.length = q.arity)
      (fill : Route.spread caller args q.arity = .ok (start,ix))
      (call : Routed program.code.items d f (.apply t count) q start (restore caller))
      (entered : Entered program trace fuel limit (d+1) q start)
      (failure : ∀ err, step program.code.items d f (.apply t count) = .error err ↔
        executeCode program.code.items (d+1) q.code start = .error err)
      (closed : ∀ done, executeCode program.code.items (d+1) q.code start = .ok done →
        EmptyStore done ∧ ∃ g, restore caller done = .ok g ∧
          step program.code.items d f (.apply t count) = .ok g ∧ Cleared done ∧ Return.Local f g)

theorem Entered.application {t count} (entered : Entered program trace fuel limit d p root)
    (here : Before program.code.items d p.code root (.apply t count) f) :
    Application program trace fuel limit d f t count := by
  have h := entered.checked
  obtain ⟨src,enough⟩ := Before.arguments h.verified here
  cases Before.route h.verified h.depth here with
  | basic no => contradiction
  | refused why bad =>
    exact .blocked why bad (Closure.refused src (Before.tracked h.verified here) enough bad)
  | partialApp name args caller load save => exact .saved name args caller load save
  | @apply _ _ q name caller start pick _ load _ called proof handoff =>
    obtain ⟨args,ix,popped,len,fill⟩ := load
    have resume : ∀ done, executeCode program.code.items (d+1) q.code start = .ok done →
        EmptyStore done ∧ ∃ g, restore caller done = .ok g := by
      intro done ran
      obtain ⟨empty,v,ok⟩ := Closure.completed src popped pick fill proof ran
      exact ⟨empty,_,by simp only [restore,ok]; rfl⟩
    refine .called q name caller start args ix popped pick len fill called
      (.applied entered here popped pick len fill called)
      (failure_iff called fun done ran => (resume done ran).2) ?_
    intro done ran
    obtain ⟨clear,g,ok⟩ := resume done ran
    exact ⟨clear,g,ok,by unfold step; rw [called,ran]; exact ok,handoff done g ran ok⟩

/-- 对到达的所有调用指令给出进入与返回条件。 -/
def Calls (program : Executable) (trace : Bool) (fuel : Nat) (limit : Option Nat)
    (d : Nat) (f : Frame) : Op → Prop
  | .invoke t args target fields slots =>
    if d < 128 then Direct program trace fuel limit d f t args target fields slots
    else step program.code.items d f (.invoke t args target fields slots) = .error (t.error "LIMIT: 调用过深")
  | .apply t k => Application program trace fuel limit d f t k
  | .function name n => ∃ g, step program.code.items d f (.function name n) = .ok g
  | .worker t name => ∃ g, step program.code.items d f (.worker t name) = .ok g
  | _ => True

theorem Entered.calls (entered : Entered program trace fuel limit d p root)
    (here : Before program.code.items d p.code root op f) :
    Calls program trace fuel limit d f op := by
  cases op <;> try exact True.intro
  case function => exact Closure.captured (Before.arguments entered.checked.verified here).2
  case worker => exact ⟨_,rfl⟩
  case apply => exact entered.application here
  case invoke =>
    rw [Calls]
    split
    · exact entered.direct_call here (by assumption)
    · rename_i deep
      have h := entered.checked.verified
      obtain ⟨_,next,w,_⟩ := Before.verified_site h here
      obtain ⟨⟨_,pick,fit⟩,_⟩ := prepare h next w
      simp only [step,executeOp,pick,fit,↓reduceIte,Nat.le_of_not_gt deep]
      rfl

end Accord.Run.Safety
