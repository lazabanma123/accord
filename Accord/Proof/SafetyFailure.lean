import Accord.Proof.SafetyStep

/-! 不依赖诊断文本回溯实际调用。直接调用无法在写回阶段丢失资源；
    至少有一个已进入的过程能解释同一个错误。 -/
namespace Accord.Run.Safety
open Acceptance Entry

variable {program : Executable} {trace : Bool} {fuel : Nat} {limit : Option Nat}
    {p : Procedure} {root f g : Frame} {d : Nat} {op : Op} {err : String}

/-- 除整槽和容器外，可以因动态值、外部服务等原因拒绝的指令。 -/
def Other (f : Frame) : Op → Prop
  | .storage (.child ..) => False
  | .text .length | .text .byteAt | .get .. | .set .. | .binary .. | .floating ..
  | .convert .. | .host .. | .pack .. | .field .. | .drop | .ret
  | .storage .. => True
  | .inactive ids => ∃ i ∈ ids, ∃ s, liveSlot f i = .ok s
  | _ => False

def Obstruction (f : Frame) (op : Op) : Prop :=
  (Memory.Whole op ∧ ¬Budget f op) ∨
  (AggregateSafety.Relevant op ∧ ¬AggregateSafety.Ready f op) ∨ Other f op

theorem AtStep.obstruction (safe : AtStep program.code d p root op f)
    (localOp : ¬callOp op) (stop : step program.code.items d f op = .error err) :
    Obstruction f op := by
  by_cases whole : Memory.Whole op
  · exact .inl ⟨whole,(safe.whole whole).2.mp ⟨_,stop⟩⟩
  by_cases aggregate : AggregateSafety.Relevant op
  · exact .inr (.inl ⟨aggregate,(safe.aggregate aggregate).2.2.mp ⟨_,stop⟩⟩)
  right; right
  cases op <;> try first
    | exact True.intro
    | exact (whole trivial).elim
    | exact (aggregate trivial).elim
    | exact (localOp rfl).elim
  case launch =>
    obtain ⟨_,_,_,_,_,_,ok,_⟩ := safe.launched
    rw [ok] at stop; contradiction
  case inactive => exact safe.inactive_iff.2.mp ⟨_,stop⟩
  case storage o =>
    cases o <;> try exact True.intro
    obtain ⟨_,_,_,_,_,_,ok,_⟩ := safe.dependency
    rw [ok] at stop; contradiction
  case' text t => cases t
  all_goals first | exact True.intro | cases stop

/-- 最深的失败过程也来自同一个 main。每个指令停止点保留扣步后的帧，
    以及该帧在 E 中的投影、权限和资源对应。 -/
inductive CauseOfFailure (program : Executable) (trace : Bool) (fuel : Nat)
    (limit : Option Nat) (err : String) : Prop where
  | test {d p root : _} (active : Entered program trace fuel limit d p root)
      (failed : executeCode program.code.items d p.code root = .error err)
      (cause : err = "内部错误：缺少操作数" ∨ err = "内部错误：需要标量")
  | limit {d p root : _} (active : Entered program trace fuel limit d p root)
      (failed : executeCode program.code.items d p.code root = .error err)
      (cause : err = "LIMIT: 超出解释步数")
  | depth {d p root t args target fields slots f : _} (active : Entered program trace fuel limit d p root)
      (failed : executeCode program.code.items d p.code root = .error err)
      (here : Before program.code.items d p.code root (.invoke t args target fields slots) f)
      (deep : 128 ≤ d) (cause : err = t.error "LIMIT: 调用过深")
  | refused {d p root t k f : _} (active : Entered program trace fuel limit d p root)
      (failed : executeCode program.code.items d p.code root = .error err)
      (here : Before program.code.items d p.code root (.apply t k) f)
      (bad : Closure.Refused program.code.items f d t k err)
  | localOp {d p root op f : _} (active : Entered program trace fuel limit d p root)
      (failed : executeCode program.code.items d p.code root = .error err)
      (here : Before program.code.items d p.code root op f)
      (safe : AtStep program.code d p root op f)
      (stop : step program.code.items d f op = .error err)
      (cause : Obstruction f op)

theorem explain (failure : Chain (Active.infer program.code.items) program.code err d p root)
    (active : Entered program trace fuel limit d p root)
    (failed : executeCode program.code.items d p.code root = .error err) :
    CauseOfFailure program trace fuel limit err := by
  induction failure with
  | test bad => exact .test active failed bad
  | limit bad => exact .limit active failed bad
  | depth deep bad here => exact .depth active failed here deep bad
  | refused here bad => exact .refused active failed here bad
  | localOp no _ _ here _ _ _ _ stop =>
    have safe := active.at_step here
    exact .localOp active failed here safe stop (safe.obstruction (program := program) no stop)
  | call _ here pick entry route fail _ ih => exact ih (.direct active here pick entry route) fail
  | applied _ here loaded pick len filled route fail _ ih =>
    exact ih (.applied active here loaded pick len filled route) fail

theorem Entered.chain (active : Entered program trace fuel limit d p root)
    (failed : executeCode program.code.items d p.code root = .error err) :
    Chain (Active.infer program.code.items) program.code err d p root := by
  have h := active.checked
  exact Entry.chain (Active.from_check program.safety.active) h.depth h.inputs (locate h.verified failed)

end Accord.Run.Safety
