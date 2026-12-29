import SHITalgebra.Derived.L1.L1Loop

/-! 已解析函数的控制流入口。函数只接收 return，词法作用域和循环
    在内部处理各自的跳转。函数体、循环体和循环后段使用同一种语法。 -/
namespace SHITalgebra.L1.Control
open Owner Creation
open Owner.Dispatch (Tag Cases)
open Owner.Aggregate (Value)
open E.Capability (Key)
open SHITalgebra.L1.Unwind (Handler Piece close closed_exit start Complete complete_from block_checked)
open Loop (Body Route Exit KontAt)

def finish (host : List Key) (hs : Cases Handler) : KontAt Unit
  | .jump _, _, _ => none
  | .ret t v, st, ns => do
    let exit ← close host st ns.eraseDups v (hs.get t)
    return fun _ => some exit

def compile (host : List Key) (hs : Cases Handler) (body : Body) : Option Piece := do
  let exits ← Loop.emit {} [] (finish host hs) body
  exits ()

variable {host : List Key} {hs : Cases Handler} {body : Body} {piece : Piece}
  {xs ys : List Instr} {ks : List Key} {t : Tag} {v : Value}

theorem finish_ok : Loop.GoodAt host (fun _ => Frame.start) (finish host hs) := by
  intro s names frame r d ctx handed
  cases d with
  | jump => contradiction
  | ret =>
    obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp handed
    cases eq
    intro i q hit
    cases hit
    exact closed_exit (Resume.dedup ctx) done

theorem checked (pass : compile host hs body = some piece) :
    E.Capability.check host piece.code = some piece.plan := by
  obtain ⟨_,built,edge⟩ := Option.bind_eq_some_iff.mp pass
  have ok := Loop.emitted start finish_ok built () piece edge
  exact E.Capability.checked.mpr ⟨E.Program.check_iff.mpr ok.resource,ok.grants⟩

-- 任意语法树至少有一条抽象路径。循环可以选择零轮。
theorem route_exists (p : Body) : ∃ ops d, Route p ops d := by
  induction p with
  | leave => exact ⟨_,_,.leave⟩
  | step _ _ ih | direct _ _ ih =>
    obtain ⟨_,_,path⟩ := ih
    first | exact ⟨_,_,.step path⟩ | exact ⟨_,_,.direct path⟩
  | branch _ _ _ ih _ =>
    obtain ⟨_,_,path⟩ := ih
    exact ⟨_,_,.left path⟩
  | scope _ _ ih jh =>
    obtain ⟨_,d,path⟩ := ih
    by_cases normal : d = .jump .fallthrough
    · subst d
      obtain ⟨_,_,rest⟩ := jh
      exact ⟨_,_,.resume path rest⟩
    · exact ⟨_,_,.jump path normal⟩
  | loop _ _ _ _ ih =>
    obtain ⟨_,_,rest⟩ := ih
    exact ⟨_,_,.loopStop rest⟩

theorem no_jump {flow : Jump.Flow} (pass : compile host hs body = some piece)
    (path : Route body xs (.jump flow)) : False := by
  obtain ⟨_,built,_⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,_,_,_,_,_,_,_,bad,_⟩ := Loop.selected start built path
  contradiction

theorem returns (pass : compile host hs body = some piece) :
    ∃ ops tag payload, Route body ops (.ret tag payload) := by
  obtain ⟨ops,d,path⟩ := route_exists body
  cases d with
  | jump => exact (no_jump pass path).elim
  | ret => exact ⟨_,_,_,path⟩

theorem located (pass : compile host hs body = some piece) (path : Route body xs (.ret t v)) :
    Loop.Located host hs Frame.start piece xs t v := by
  obtain ⟨_,built,edge⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,_,_,_,_,ctx,src,step,done,extend⟩ := Loop.selected start built path
  obtain ⟨exit,closed,eq⟩ := Option.bind_eq_some_iff.mp done
  cases eq
  refine ⟨_,_,_,_,_,Resume.dedup ctx,src,step,closed,?_⟩
  intro ys ks seen
  obtain ⟨q,hit,trace⟩ := extend () ys ks ⟨exit,rfl,seen⟩
  rw [edge] at hit
  cases hit
  exact trace

theorem execution (pass : compile host hs body = some piece) (path : Route body xs (.ret t v))
    (use : Run (hs.get t).body ys ks) :
    ∃ ops names, Resume.source ops = xs ∧ Complete host piece (hs.get t) v names ops ys ks := by
  obtain ⟨_,_,_,ops,_,ctx,src,step,atExit,extend⟩ := located pass path
  exact ⟨ops,_,src,complete_from (checked pass) ctx step atExit extend use⟩

-- 任意有限源路径的返回前缀都可以在自动清理的中间截断。
theorem safe_prefix {d : Exit} (pass : compile host hs body = some piece) (path : Route body xs d) :
    ∃ ops, Resume.source ops = xs ∧ ∀ cut, List.IsPrefix cut ops →
      Owner.SafeRun cut := by
  obtain ⟨_,built,_⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,_,_,ops,_,_,src,step,_⟩ := Loop.selected start built path
  have wf : NoFuture {} := by intro a s gen hit; cases hit
  exact ⟨ops,src,fun _ pre =>
    E.prefix_sound (block_checked (host := host) step).resource wf rfl .done pre⟩

end SHITalgebra.L1.Control
