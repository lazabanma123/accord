# Accord 标准库

路径从 `stdlib/` 起算，以 `std` 开头，目录和文件名用点连接，省略 `.ac`。例如 [Vec](collections/vec.ac) 在 `collections/` 下，程序写 `import std.collections.vec;`。下表省略 `std.` 前缀。[语言手册](../docs/language/README.md#标准库)给出用法和限制。

用 `Vec.try_new(i32, 4)` 创建向量，再用 `xs.try_push(1)` 和 `xs.len()` 操作它。需要 `xs.fold(...)` 或 `xs.try_map(...)` 时导入 `std.collections.iter`。多参数集合操作请在一对括号内给齐实参。见[方法调用规则](../docs/language/README.md#方法调用)和[集合示例](../examples/collection-methods.ac)。

要读写向量中的 Move 元素，用[词法借用](../docs/language/README.md#词法借用)。例如 `let row: ref Vec(i32) = rows[i] else { return -1; };`。改成 `mut` 可以在块内修改这一行，退出时自动归还。需要一个独立的 Copy 值时仍用 `rows.get(i)`。

也可以调用 `rows.at(i)` 借读、`rows.at_mut(i)` 修改。两者都用标准库 `Option` 报告越界。自定义容器可以沿用这套[单源借用出口](../docs/language/README.md#单源借用出口)，例如[私有槽表](../Tests/fixtures/loan-result/slots.ac)。

复制 `Copy` 元素的区间时，向另一向量追加用 [`dst.try_extend_from(src, start, stop)`](../docs/language/README.md#动态向量)，在原向量内移动副本用 `v.copy_within(start, stop, dest)`。逐项借用哈希表中的值用 [`m.value_at(i)` 或 `m.value_at_mut(i)`](../docs/language/hashmap.md#按位置遍历值)。

## 基础与平台

| 目录 | 导入名 | 用途 |
| --- | --- | --- |
| [core](core/) | `core.eq`、`core.hash`、`core.option`、`core.result`、`core.release` | 相等比较与哈希、可选值、结果和作用域清理 |
| [numeric](numeric/) | `numeric.int`、`numeric.float`、`numeric.math`、`numeric.num` | 受检的 i32 加法、整数取小取大与区间限制、浮点解析与格式化、[数学与数值转换](../docs/language/math89.md) |
| [text](text/) | `text.str`、`text.string`、`text.utf8`、`text.fmt` | [UTF-8 文本](../docs/language/string.md)、[整数显示与解析](../docs/language/format.md) |
| [memory](memory/) | `memory.alloc`、`memory.owned`、`memory.arena`、`memory.mem` | 分配、初始化、区域分配与交换。当前 `exchange` 只接收 `Owned(i32)` |
| [collections](collections/) | `collections.vec`、`collections.hashmap`、`collections.set`、`collections.iter` | 向量、[哈希表与集合](../docs/language/hashmap.md)、[范围和迭代器](../docs/language/iter.md) |
| [concurrency](concurrency/) | `concurrency.task`、`concurrency.parallel` | 启动任务、取回结果、等待和[分段并行](../docs/language/parallel.md) |
| [platform](platform/) | `platform.bytes`、`platform.process`、`platform.io`、`platform.dir`、`platform.net`、`platform.fs`、`platform.time` | 借用 C 字节视图、进程、[分块读取](../docs/language/platform87.md#分块读取文件)、[文件、目录、网络与时钟](../docs/language/platform87.md) |
| [lang](lang/) | `lang.contract`、`lang.reflect` | 契约、反射与派生 |

导入平台模块不会授予调用者能力。目录、网络和时钟的 Windows 实现见 [hosts/windows.c](hosts/windows.c)，通过 `--host` 选择。

## 外部扩展

`std.core` 仍属于标准库。计数池、显式 GC、实验容器和扩展宏已迁至独立仓库 `accord-boost`，表中列出的旧导入名不再解析。只用标准库时无需下载 Boost。

每个包使用自己的 `accord.toml`。假设应用目录与 `accord-boost` 同级，在应用的[本地依赖](../docs/language/README.md#本地包依赖)中声明需要的包。

```toml
[dependencies]
rc = { path = "../accord-boost/rc" }
```

在应用源码中写 `import rc.pool;`。新导入名的第一段对应清单中的依赖名，可以改名。使用可选值时显式导入 `std.core.option`。以计数池为例，用 `RcRuntime.runtime(serial)` 建池，用 `pool.share(first)` 增持。其余调用和宏所需的配套导入见 Boost 的 `examples/src/demo/`。

| 原导入 | 新导入 |
| --- | --- |
| `std.runtime.identity` | `identity.serial` |
| `std.runtime.rc` | `rc.pool` |
| `std.runtime.tracing` | `gc.tracing` |
| `std.runtime.gc` | `gc.api` |
| `std.experiments.collections.slotmap` | `slotmap.table` |
| `std.experiments.collections.graph` | `graph.directed` |
| `std.experiments.collections.ecs` | `ecs.columns` |
| `std.lang.di` | `di.inject` |
| `std.lang.oop` | `oop.inherit` |
| `std.experiments.concurrency.par` | `par.pair` |
| `std.experiments.lang.managed` | `managed.integer` |
| `std.experiments.lang.lift` | `lift.integer` |
| `std.forbidden.gc` | `forbidden.gc` |

## 从导入名找到实现

- [StdSources.lean](../Accord/Frontend/StdSources.lean) 登记普通库、契约模板和生成器。[Stdlib.lean](../Accord/Frontend/Stdlib.lean) 连接平台声明。`std.platform.io` 带入 `std.platform.process`，`std.platform.dir` 还需要内部的 [dir_host.ac](platform/dir_host.ac)。
- [prelude.ac](core/prelude.ac) 由解析器预载。[propagation.ac](core/propagation.ac) 提供预置 `or_else!` 和 `try!` 模板，这两份内部源码都不单独导入。`std.lang.reflect` 的生成器在 [reflect.ac](lang/reflect.ac)，[reflect_types.ac](lang/reflect_types.ac) 和 [declarations.ac](lang/declarations.ac) 为生成器提供内部声明。
- 契约模板和声明生成器使用文件头的 `import`，例如 `import std.lang.contract;`。普通模块还可以用 `let v = import!(std.collections.vec);` 绑定名字。
