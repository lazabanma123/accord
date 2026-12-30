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
  | "lang.contract" => some (include_str "../../stdlib/lang/contract.ac")
  | _ => none

def generators? : String → Option String
  | "forbidden.gc" => some (include_str "../../stdlib/forbidden/gc.ac")
  | "experiments.lang.lift" => some (include_str "../../stdlib/experiments/lang/lift.ac")
  | "lang.di" => some (include_str "../../stdlib/lang/di.ac")
  | "lang.reflect" => some (include_str "../../stdlib/lang/reflect.ac")
  | "lang.oop" => some (include_str "../../stdlib/lang/oop.ac")
  | "concurrency.parallel" => some (include_str "../../stdlib/concurrency/parallel.ac")
  | "experiments.collections.ecs" => some (include_str "../../stdlib/experiments/collections/ecs.ac")
  | "experiments.concurrency.par" => some (include_str "../../stdlib/experiments/concurrency/par.ac")
  | _ => none

def library? : String → Option Library
  | "text.fmt" => some {source := include_str "../../stdlib/text/fmt.ac"}
  | "text.utf8" => some {source := include_str "../../stdlib/text/utf8.ac"}
  | "text.str" => some {source := include_str "../../stdlib/text/str.ac", primitives := ["str.len","str_byte_at"]}
  | "text.string" => some {source := include_str "../../stdlib/text/string.ac", privateFields := ["String"]}
  | "numeric.num" => some {source := include_str "../../stdlib/numeric/num.ac"}
  | "numeric.math" => some {source := include_str "../../stdlib/numeric/math.ac"}
  | "numeric.float" => some {source := include_str "../../stdlib/numeric/float.ac"}
  | "platform.io" => some {source := include_str "../../stdlib/platform/io.ac"}
  | "platform.fs" => some {source := include_str "../../stdlib/platform/fs.ac"}
  | "platform.dir" => some {source := include_str "../../stdlib/platform/dir.ac"}
  | "runtime.identity" => some {source := include_str "../../stdlib/runtime/identity.ac"}
  | "experiments.collections.slotmap" => some {source := include_str "../../stdlib/experiments/collections/slotmap.ac", privateFields := ["SlotMap"]}
  | "runtime.gc" => some {source := include_str "../../stdlib/runtime/gc.ac"}
  | "runtime.tracing" => some {
      source := include_str "../../stdlib/runtime/tracing.ac", privateClone := true
      privateFields := ["Gc","GcRuntime","GcNode","GcVisit","GcRoot"]}
  | "runtime.rc" => some {
      source := include_str "../../stdlib/runtime/rc.ac", privateClone := true
      privateFields := ["Strong","Weak","RcRuntime","RcEntry","RcQuery"]}
  | "experiments.lang.managed" => some {source := include_str "../../stdlib/experiments/lang/managed.ac"}
  | "experiments.collections.graph" => some {source := include_str "../../stdlib/experiments/collections/graph.ac", privateFields := ["Graph"]}
  | "core.hash" => some {source := include_str "../../stdlib/core/hash.ac"}
  | "collections.hashmap" => some {
      source := include_str "../../stdlib/collections/hashmap.ac",
      privateFields := ["HashMap","HashBucket","HashProbe"]}
  | "collections.set" => some {source := include_str "../../stdlib/collections/set.ac", privateFields := ["Set"]}
  | "collections.iter" => some {source := include_str "../../stdlib/collections/iter.ac", privateFields := ["Iterator"]}
  | "collections.vec" => some {source := include_str "../../stdlib/collections/vec.ac", privateFields := ["Vec"]}
  | "memory.arena" => some {source := include_str "../../stdlib/memory/arena.ac"}
  | "memory.alloc" => some {source := include_str "../../stdlib/memory/alloc.ac", primitives := ["valid_layout","buffer_size","buffer_align","buffer_byte"]}
  | "memory.owned" => some {source := include_str "../../stdlib/memory/owned.ac", primitives := ["value_size","value_align","init_buffer"]}
  | "core.release" => some {source := include_str "../../stdlib/core/release.ac"}
  | "core.eq" => some {source := include_str "../../stdlib/core/eq.ac"}
  | "numeric.int" => some {source := include_str "../../stdlib/numeric/int.ac", primitives := ["add_overflow"]}
  | "core.result" => some {source := include_str "../../stdlib/core/result.ac"}
  | "core.option" => some {source := include_str "../../stdlib/core/option.ac"}
  | "memory.mem" => some {source := include_str "../../stdlib/memory/mem.ac", primitives := ["replace"]}
  | _ => none

-- 公开的平台模块也按相对路径登记。dir_host 仅由 dir 隐式带入。
def platformSources : List (String × String) := [
  ("platform.bytes", include_str "../../stdlib/platform/bytes.ac"),
  ("concurrency.task", include_str "../../stdlib/concurrency/task.ac"),
  ("platform.process", include_str "../../stdlib/platform/process.ac"),
  ("platform.time", include_str "../../stdlib/platform/time.ac"),
  ("platform.net", include_str "../../stdlib/platform/net.ac")]

def isModule (path : String) : Bool :=
  (library? path).isSome || platformSources.any (·.1 == path)

end Accord.Stdlib
