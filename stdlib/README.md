# Accord 标准库

路径从 `stdlib/` 起算，以 `std` 开头，目录和文件名用点连接，省略 `.ac`。例如 [Vec](collections/vec.ac) 在 `collections/` 下，程序写 `import std.collections.vec;`。下表省略 `std.` 前缀。[语言手册](../docs/language/README.md#标准库)给出用法和限制。

用 `Vec.try_new(i32, 4)` 创建向量，再用 `xs.try_push(1)` 和 `xs.len()` 操作它。需要 `xs.fold(...)` 或 `xs.try_map(...)` 时导入 `std.collections.iter`。多参数集合操作请在一对括号内给齐实参。见[方法调用规则](../docs/language/README.md#方法调用)和[集合示例](../examples/collection-methods.ac)。

## 基础与平台

| 目录 | 导入名 | 用途 |
| --- | --- | --- |
| [core](core/) | `core.eq`、`core.hash`、`core.option`、`core.result`、`core.release` | 相等比较与哈希、可选值、结果和作用域清理 |
| [numeric](numeric/) | `numeric.int`、`numeric.float`、`numeric.math`、`numeric.num` | 受检的 i32 加法、浮点解析与格式化、[数学与数值转换](../docs/language/math89.md) |
| [text](text/) | `text.str`、`text.string`、`text.utf8`、`text.fmt` | [UTF-8 文本](../docs/language/string.md)、[整数显示与解析](../docs/language/format.md) |
| [memory](memory/) | `memory.alloc`、`memory.owned`、`memory.arena`、`memory.mem` | 分配、初始化、区域分配与交换。当前 `exchange` 只接收 `Owned(i32)` |
| [collections](collections/) | `collections.vec`、`collections.hashmap`、`collections.set`、`collections.iter` | 向量、[哈希表与集合](../docs/language/hashmap.md)、[范围和迭代器](../docs/language/iter.md) |
| [runtime](runtime/) | `runtime.identity`、`runtime.rc`、`runtime.gc`、`runtime.tracing` | 池编号、强弱句柄、显式根与标记清扫 |
| [concurrency](concurrency/) | `concurrency.task`、`concurrency.parallel` | 启动任务、取回结果、等待和[分段并行](../docs/language/parallel.md) |
| [platform](platform/) | `platform.bytes`、`platform.process`、`platform.io`、`platform.dir`、`platform.net`、`platform.fs`、`platform.time` | 借用 C 字节视图、进程、[文件、目录、网络与时钟](../docs/language/platform87.md) |
| [lang](lang/) | `lang.contract`、`lang.reflect`、`lang.di`、`lang.oop` | 契约、反射与派生、参数注入和静态方法转发 |

导入平台模块不会授予调用者能力。目录、网络和时钟的 Windows 实现见 [hosts/windows.c](hosts/windows.c)，通过 `--host` 选择。

[std.runtime.rc](runtime/rc.ac) 管理 `i32` 载荷。`rc.share` 增持，`parent!(pool)` 和 [Release](core/release.ac) 在退出作用域时把强句柄交回发行池。也可以用 `rc.give_back` 提前归还。参见[两池对照](../examples/counted-scope.ac)。

[std.runtime.gc](runtime/gc.ac) 在 [std.runtime.tracing](runtime/tracing.ac) 上提供 `gc.new`、`gc.link`、`gc.collect` 等入口。旧的 `gc_*` 拼写仍可用。

## 实验与禁术

以下模块随编译器分发，方便复现[示例](../examples/README.md)。

| 目录 | 导入名 | 实验边界 |
| --- | --- | --- |
| [experiments/collections](experiments/collections/) | `experiments.collections.slotmap`、`experiments.collections.graph` | 用带世代的 ID 连接节点，当前节点载荷为 i32 |
| [experiments/collections](experiments/collections/) | `experiments.collections.ecs` | [根据 Copy 行生成多列 Vec](../docs/language/ecs.md)，逐行追加、读取和修改 |
| [experiments/concurrency](experiments/concurrency/) | `experiments.concurrency.par` | 两个工作函数共享一份 `Owned(i32)` 输入 |
| [experiments/lang](experiments/lang/) | `experiments.lang.managed`、`experiments.lang.lift` | 池内整数操作与受限的 i32 函数组改写 |
| [forbidden](forbidden/) | `forbidden.gc` | [召唤垃圾回收器](../docs/language/README.md#用模块宏管理整数对象)，以 `program` 的返回值为唯一根收集一次 |

## 从导入名找到实现

- [StdSources.lean](../Accord/Frontend/StdSources.lean) 登记普通库、契约模板和生成器。[Stdlib.lean](../Accord/Frontend/Stdlib.lean) 连接平台声明。`std.platform.io` 带入 `std.platform.process`，`std.platform.dir` 还需要内部的 [dir_host.ac](platform/dir_host.ac)。
- [prelude.ac](core/prelude.ac) 由解析器预载。[propagation.ac](core/propagation.ac) 提供预置 `try!` 模板，这两份内部源码都不单独导入。`std.lang.reflect` 的生成器在 [reflect.ac](lang/reflect.ac)，[reflect_types.ac](lang/reflect_types.ac) 和 [declarations.ac](lang/declarations.ac) 为生成器提供内部声明。
- 契约模板和声明生成器使用文件头的 `import`，例如 `import std.lang.contract;`。普通模块还可以用 `let v = import!(std.collections.vec);` 绑定名字。
