import Accord.IR.Instructions

/-! 最终过程和降级器共用的权限检查。共享名不能接收新对象，也不能
    通过未产生整槽写指令的操作改动对象内容。第零列留给默认堆。 -/
namespace Accord

namespace Lower

def canWrite (params : List Passing) (id : Nat) : Bool :=
  id == 0 || params[id-1]? != some .shared

def canExport (params : List Passing) (id : Nat) : Bool :=
  id != 0 && canWrite params id

def respects (params : List Passing) (readonly : List Nat) (op : Op) : Bool :=
  let writable := fun id => canWrite params id && !readonly.contains id
  let fieldsOK := fun xs => (ResultPorts.owners xs).all writable
  match op with
  | .mem (.write x _) _ | .mem (.free x) _ | .set x => writable x
  | .mem (.move x y) _ => writable x && writable y
  | .mem (.create x ..) _ | .acquire x .. | .fresh x .. | .duplicate _ x .. | .vacant x _ => writable x
  | .elements (.append b x ty) _ | .elements (.take b x ty _) _ =>
    writable b && (!ty.resource || writable x)
  | .elements (.set b ..) _ | .elements (.swapLast b ..) _ => writable b
  | .elements (.relocate b dst) _ => writable b && writable dst
  | .seal id fields | .openCell id fields _ => writable id && fieldsOK fields
  | .gather fields => (ResultPorts.owners fields).all (canExport params)
  | .invoke _ args target fields _ =>
    (args.all fun (mode,x) => (!mode.heap || x != 0) && (!mode.exclusive || writable x)) &&
      (ResultPorts.targets target fields).all writable
  | .elements (.get ..) _ | .mem (.read ..) _ | .port .. | .storage .. | .host .. | .launch .. |
    .worker .. | .apply .. | .function .. | .binary .. | .floating .. | .convert .. | .text .. |
    .push .. | .drop | .get .. | .ret | .pack .. | .field .. | .inactive .. | .available => true

end Lower

def Procedure.accessOK (p : Procedure) : Bool :=
  p.output.all (Lower.canExport p.modes) && p.code.allOps (Lower.respects p.modes [])

end Accord
