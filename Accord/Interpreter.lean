import Accord.Frontend.Stage
import Accord.IR.ResourceCheck
import Accord.Interpreter.ScopedRelease
import Accord.Backend.C11

namespace Accord

-- 解释和原生生成使用同一个经检查的模块，保留产生它的授权和原始外部签名。
structure Executable where
  private mk ::
  sourceModule : Module
  code : CheckedProcedures
  grants : List String
  authorized : Boundary.authorize code.items grants = .ok ()
  entry : ExitPorts.Main code.items
  safety : ResourceCheck.Certified code.items

private def authorizeProgram (m : Module) (code : CheckedProcedures) (grants : List String) :
    Check {p : Executable // p.grants = grants} := do
  match ok : Boundary.authorize code.items grants with
  | .error msg => throw msg
  | .ok () =>
    let ⟨entry⟩ ← ExitPorts.main code.items
    let ⟨safety⟩ ← ResourceCheck.certify code.items
    return ⟨⟨m,code,grants,ok,entry,safety⟩,rfl⟩

def checkProgram (src : SourceText) (target : IntTarget := {}) (limits : Stage.Limits := {})
    (grants : List String := []) : Check Executable := do
  let m ← Stage.prepare src target limits
  let (code,_) ← compileChecked m
  return (← authorizeProgram m code grants).val

private def prepareProgramCached (src : SourceText) (limits : Stage.Limits)
    (parts : Stage.Cache) (previous : LowerCache) :
    Check (Module × CheckedProcedures × Stage.Cache × LowerCache × Nat × Nat × Nat) := do
  let (m,parts,files) ← Stage.prepareCached src limits parts
  let (code,_,next,reused,lowered) ← compileCached m true previous
  return (m,code,parts,next,files,reused,lowered)

-- 查看同样复核最终过程，不要求运行授权，也不构造 Executable。
def analyzeProgramCached (src : SourceText) (limits : Stage.Limits)
    (parts : Stage.Cache) (previous : LowerCache) :
    Check (Module × CheckedProcedures × Stage.Cache × LowerCache × Nat × Nat × Nat) := do
  let result ← prepareProgramCached src limits parts previous
  let _ ← ResourceCheck.certify result.2.1.items
  return result

def checkProgramCached (src : SourceText) (limits : Stage.Limits) (grants : List String)
    (parts : Stage.Cache) (previous : LowerCache) :
    Check (Executable × Stage.Cache × LowerCache × Nat × Nat × Nat) := do
  let (m,code,parts,next,files,reused,lowered) ← prepareProgramCached src limits parts previous
  return ((← authorizeProgram m code grants).val,parts,next,files,reused,lowered)

def Executable.run (program : Executable) (traceEvents := false) (fuel := 1000000)
    (heapLimit : Option Nat := none) : Check Output :=
  interpret program.code.items traceEvents fuel heapLimit program.grants

def Executable.emitC (program : Executable) (host := false) : Check String :=
  let m := program.sourceModule
  C11.emit program.code.items (if host then some m else none) m.libraries
    (if m.libraries.contains "platform.process" then some m else none)

def checkModule (src : SourceText) (target : IntTarget := {}) (limits : Stage.Limits := {})
    (grants : List String := []) : Check (Module × Array Procedure) := do
  let program ← checkProgram src target limits grants
  return (program.sourceModule,program.code.items)

def checkSource (src : SourceText) (target : IntTarget := {}) (limits : Stage.Limits := {})
    (grants : List String := []) : Check (Array Procedure) := do
  return (← checkModule src target limits grants).2

def runSource (src : SourceText) (traceEvents := false) (fuel := 1000000)
    (heapLimit : Option Nat := none) (target : IntTarget := {}) (limits : Stage.Limits := {})
    (grants : List String := []) : Check Output := do
  (← checkProgram src target limits grants).run traceEvents fuel heapLimit

end Accord
