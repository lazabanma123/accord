/-! 静态收录的 Accord 源码。模块按需合并，预置的类型别名由解析器单独读取。 -/
namespace Accord.Stdlib

structure Library where
  source : String
  primitives : List String := []
  privateFields : List String := []
  -- 私有 Move 记录可选择只允许库本身逐字段克隆。
  privateClone : Bool := false

-- 编译期只收录库内给出的声明生成器，不注册同名指令。
def templates? : String → Option String
  | "contract" => some (include_str "../../stdlib/contract.ac")
  | _ => none

def generators? : String → Option String
  | "forbidden.gc" => some (include_str "../../stdlib/forbidden/gc.ac")
  | "lang.lift" => some (include_str "../../stdlib/lang/lift.ac")
  | "lang.di" => some (include_str "../../stdlib/lang/di.ac")
  | "lang.reflect" => some (include_str "../../stdlib/lang/derive.ac")
  | "lang.oop" => some (include_str "../../stdlib/lang/oop.ac")
  | "par" => some (include_str "../../stdlib/par.ac")
  | _ => none

def library? : String → Option Library
  | "math" => some {source := include_str "../../stdlib/math.ac"}
  | "float" => some {source := include_str "../../stdlib/float.ac"}
  | "io" => some {source := include_str "../../stdlib/io.ac"}
  | "dir" => some {source := include_str "../../stdlib/dir.ac"}
  | "runtime" => some {source := include_str "../../stdlib/runtime.ac"}
  | "slotmap" => some {source := include_str "../../stdlib/slotmap.ac", privateFields := ["SlotMap"]}
  | "tracing" => some {
      source := include_str "../../stdlib/tracing.ac", privateClone := true
      privateFields := ["Gc","GcRuntime","GcNode","GcVisit","GcRoot"]}
  | "counted" => some {
      source := include_str "../../stdlib/counted.ac", privateClone := true
      privateFields := ["Strong","Weak","RcRuntime","RcEntry","RcQuery"]}
  | "lang.managed" => some {source := include_str "../../stdlib/lang/managed.ac"}
  | "graph" => some {source := include_str "../../stdlib/graph.ac", privateFields := ["Graph"]}
  | "rc" => some {source := include_str "../../stdlib/rc.ac", privateFields := ["Rc"]}
  | "vec" => some {source := include_str "../../stdlib/vec.ac", privateFields := ["Vec"]}
  | "arena" => some {source := include_str "../../stdlib/arena.ac"}
  | "alloc" => some {source := include_str "../../stdlib/alloc.ac", primitives := ["valid_layout","buffer_size","buffer_align","buffer_byte"]}
  | "owned" => some {source := include_str "../../stdlib/owned.ac", primitives := ["value_size","value_align","init_buffer"]}
  | "release" => some {source := include_str "../../stdlib/release.ac"}
  | "eq" => some {source := include_str "../../stdlib/eq.ac"}
  | "int" => some {source := include_str "../../stdlib/int.ac", primitives := ["add_overflow"]}
  | "result" => some {source := include_str "../../stdlib/result.ac"}
  | "option" => some {source := include_str "../../stdlib/option.ac"}
  | "mem" => some {source := include_str "../../stdlib/mem.ac", primitives := ["replace"]}
  | _ => none

end Accord.Stdlib
