# Accord 标准库

路径从 `stdlib/` 起算，以 `std` 开头，目录和文件名用点连接，省略 `.ac`。例如 [Vec](collections/vec.ac) 在 `collections/` 下，程序写 `import std.collections.vec;`。下表省略 `std.` 前缀。[语言手册](../docs/language/README.md#标准库)给出用法和限制。

## 基础与平台

| 目录 | 导入名 | 用途 |
| --- | --- | --- |
| [core](core/) | `core.eq`、`core.option`、`core.result`、`core.release` | 相等比较、可选值、结果和作用域清理 |
| [numeric](numeric/) | `numeric.int`、`numeric.float`、`numeric.math` | 受检的 i32 加法、浮点解析与格式化、标量数学 |
| [memory](memory/) | `memory.alloc`、`memory.owned`、`memory.arena`、`memory.mem` | 分配、初始化、区域分配与交换。当前 `exchange` 只接收 `Owned i32` |
| [collections](collections/) | `collections.vec` | 可扩容的 `Vec T` |
| [concurrency](concurrency/) | `concurrency.task` | 启动任务、取回结果和等待 |
| [platform](platform/) | `platform.bytes`、`platform.process`、`platform.io`、`platform.dir`、`platform.net` | 借用 C 字节视图、进程、文件、目录和网络 |
| [lang](lang/) | `lang.contract`、`lang.reflect`、`lang.di`、`lang.oop` | 契约、反射与派生、参数注入和静态方法转发 |

导入平台模块不会授予调用者能力。目录和网络的 Windows 实现见 [hosts/windows.c](hosts/windows.c)，通过 `--host` 选择。

## 实验与禁术

以下模块随编译器分发，方便复现[示例](../examples/README.md)。

| 目录 | 导入名 | 实验边界 |
| --- | --- | --- |
| [experiments/collections](experiments/collections/) | `experiments.collections.slotmap`、`experiments.collections.graph` | 用带世代的 ID 连接节点，当前节点载荷为 i32 |
| [experiments/concurrency](experiments/concurrency/) | `experiments.concurrency.par` | 两个工作函数共享一份 `Owned i32` 输入 |
| [experiments/runtime](experiments/runtime/) | `experiments.runtime.runtime`、`experiments.runtime.rc`、`experiments.runtime.counted`、`experiments.runtime.tracing` | 池编号、两种引用计数实现、显式根和清扫 |
| [experiments/lang](experiments/lang/) | `experiments.lang.managed`、`experiments.lang.lift` | 池内整数操作与受限的 i32 函数组改写 |
| [forbidden](forbidden/) | `forbidden.gc` | [召唤垃圾回收器](../docs/language/README.md#用模块宏管理整数对象)，以 `program` 的返回值为唯一根收集一次 |

[std.experiments.runtime.rc](experiments/runtime/rc.ac) 的 `clone` 和自动减持依赖 `RcKey` 与 `pool_*`。[std.experiments.runtime.counted](experiments/runtime/counted.ac) 用普通 Accord 实现显式计数池。`parent! pool` 让 [Release](core/release.ac) 在作用域结束时把强句柄交回发行池，接口仍只接收 `Self`。也可以用 `rc_return` 提前归还。参见[两池对照](../examples/counted-scope.ac)。

## 从导入名找到实现

- [StdSources.lean](../Accord/Frontend/StdSources.lean) 登记普通库、契约模板和生成器。[Stdlib.lean](../Accord/Frontend/Stdlib.lean) 连接平台声明。`std.platform.io` 带入 `std.platform.process`，`std.platform.dir` 还需要内部的 [dir_host.ac](platform/dir_host.ac)。
- [prelude.ac](core/prelude.ac) 由解析器预载。`std.lang.reflect` 的生成器在 [reflect.ac](lang/reflect.ac)，[reflect_types.ac](lang/reflect_types.ac) 和 [declarations.ac](lang/declarations.ac) 为生成器提供内部声明。
- 契约模板和声明生成器使用文件头的 `import`，例如 `import std.lang.contract;`。普通模块还可以用 `let v = import! std.collections.vec;` 绑定名字。
