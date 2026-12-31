# Accord v2 与 SHITalgebra

**静态资源安全、标准库级语言范式与证明驱动的 C11 优化**

**报告版本：** 0.2.0（2026-12-30）\
**示例语法：** Accord v2，提交 `9b7d30e`（2026-12-30）\
**作者：** lazabanma\
**协助（Assisted by）：** Gemini Neon, GPT Astra\
**许可证：** BSD-3-Clause（[LICENSE](../LICENSE)）\
**语言：** [English (Master)](TechnicalReport.md) · 中文版

> **版本说明**　下文使用 `9b7d30e` 的模块名和复现命令。当前版本已将部分扩展迁至 `accord-boost`，见[导入迁移表](../stdlib/README.md#外部扩展)。当前基准用 `derive` 替换了 `godhood`。

---

## 概览

**Accord v2** 是一门用 Lean 4（`v4.36.0`）实现的实验性系统编程语言。编译器在运行前检查资源归属，并在作用域出口自动安排清理。移交使旧绑定失效。即使在不会执行的分支里，检查器也会拒绝再次使用旧绑定，但允许用同名建立新绑定。对于已支持的程序，可以用 Lean 参考解释器运行，也可以生成 C11 交给 Clang 编译。第 4 节说明了两种执行方式如何处理外部调用。

```accord
fn add = x: i32 -> y: i32 -> i32 {
    x + y
}

fn main = () -> i32 {
    let a = heap.new(7);
    let b = a;
    b.write(add(b.read(), 35));
    b.read()
}
```

在 [move.ac](../examples/move.ac) 中，`let b = a` 把同一块堆内存的所有权移交给 `b`。嵌套调用先读出 7，加上 35，再将 42 写回。函数通过最后一次 `b.read()` 返回 42，退出作用域时自动释放这块内存。[反例](../examples/invalid/moved.ac)在 `if false` 中读取 `a`，静态检查仍会报 `MOVED`。

这个版本主要做成三件事：

1. **一套用 Lean 4 验证的核心资源模型（`SHITalgebra`）。** 核心资源模型独立放在 **SHITalgebra**（*Scoped Handoff and Invariant Transformation Algebra*，作用域交接与不变量变换代数）库中，涵盖 **260 个 Lean 模块**、**8,923 条定理声明**（含 Lean 自动生成条目），全库 **零 `sorryAx`**，仅依赖 Lean 三个标准公理。它证明了 `E` 模型上的前缀安全与退出闭合性、固定整槽直线块模型中八条核心规则的不可冗余性、未索引函数式名字环境的精确最坏查找界（$\Theta(m^2)$），以及索引版检查器与参考规格返回值完全一致（`lower_eq`），实测长移交链（$n = 256$）提速 **19.1×**。
2. **极简核心 + 把范式与运行时放进标准库。** Accord 保持很小的静态核心，把 OOP 转发（`std.lang.oop`）、契约宏（生成由 LIR 检查的已有条件）、引用计数池（`std.runtime.rc`）、标记清扫 GC（`std.runtime.tracing`）以及受限的 `i32` 模块级 GC 改写（`std.forbidden.gc` / [`summon_garbage_collector!()`](https://github.com/lazabanma123/accord/blob/9b7d30ef8e8eaa1dadf4158ba96487bd7f001f92/examples/godhood.ac)，在 `program` 返回后以结果为根收集一次）放进 `stdlib/`。它们展开的代码仍须经过同一套静态检查。
3. **不放松安全语义，用局部引理帮 C11 后端提速。** Lean 在明确前提下证明各优化条件的局部数学性质，对照测试负责检验循环识别器与生成的 C 代码。在 Clang `-O2` 的历史单仓微基准上，Accord 在 `Cells`（12,288 趟、30 轮交错）上跑出 **`40.05 ms` 对手写 C `40.36 ms`**，在 10.7 亿次受检整数更新上经由每轮处理 8 个元素的向量化循环跑到 **`98.95 ms`**（对照带溢出检查手写 C `218.41 ms`、无检查手写 C `120.86 ms`）。

第 7 节会明确列出哪些部分已由 Lean 机器证明，哪些部分目前由对照测试和审计把关。

---

## 1. 为什么要这样设计 Accord？

Accord 的设计围绕三项取舍展开。

- **自动检查与证明成本。** 交互式证明可以验证并发数据结构的细致性质。日常构建中，我们希望编译器能自动完成资源安全检查。
- **核心规模与易用性。** 每在编译器中增加一种编程范式，就多一组要维护的规则。标准库宏能让核心保持精简，前提是展开结果易读，并且仍受静态检查约束。
- **安全语义与生成代码的效率。** 溢出检查、下标检查和 NaN 处理为相应情形规定了明确行为。在热循环里逐次执行这些操作，可能妨碍向量化。

Accord 为此采取了四项设计。

1. **保持核心精简。** 核心构造包括 `let`、`fn`、`struct`/`enum`、`interface`/`impl`、词法作用域、结构化控制流（`if`/`while`/`match`）与自动清理。
2. **一次降级，共用三种视图。** 计算（**CIR**）、资源检查（**RIR**）和标量契约（**LIR**）共用[绑定、移交与清理决策](architecture/README.md)。资源检查由 `Accord/IR/Lower.lean`、`Accord/IR/Flow.lean` 与 `E` 共同完成。
3. **在标准库里构建抽象。** 编译期 L2 函数支持 `quote`、反射、声明宏与模块宏。[标准库示例](https://github.com/lazabanma123/accord/blob/9b7d30ef8e8eaa1dadf4158ba96487bd7f001f92/examples/README.md)包括 OOP 转发、契约宏、`std.runtime.rc` 和 `std.runtime.tracing`。计数池存储 `i32` 载荷。在[返回句柄的示例](https://github.com/lazabanma123/accord/blob/9b7d30ef8e8eaa1dadf4158ba96487bd7f001f92/examples/rc-return.ac)中，`Option(Strong) parent!(pool)` 标明返回的强句柄由 `pool` 发行。退出作用域时，[`Strong` 的 `Release` 实现](https://github.com/lazabanma123/accord/blob/9b7d30ef8e8eaa1dadf4158ba96487bd7f001f92/stdlib/runtime/rc.ac)将句柄交还给这个池。展开后的代码仍接受静态检查。
4. **用局部证明指导优化。** 后端根据静态分析或入口预检选择快速路径。增长循环的入口预检失败时，程序回退至原受检循环。

---

## 2. 仓库里有什么

同一份 Lake 配置（[lakefile.toml](../lakefile.toml)）构建两个 Lean 4 库：

| 模块 | 路径 | 干什么用 |
| --- | --- | --- |
| **资源代数与证明** | `SHITalgebra/`（`SHITalgebra.lean`） | 独立的资源模型、检查器 `E`、代数性质、复杂度紧界与反例（`Core/`、`Derived/`、`Examples/`）。可单独 `import SHITalgebra` 使用。 |
| **语言与编译器** | `Accord/`（`Accord.lean`、`Main.lean`） | 解析器/类型流/宏展开（`Frontend/`）、IR 与检查器（`IR/`）、参考解释器（`Interpreter/`）、源码到 `E` 的连接证明（`Proof/`）、局部优化引理（`Optimization/`）与 C11 后端（`Backend/C11/`）。 |
| **标准库** | [`stdlib/`](../stdlib/README.md) | `collections.vec`、`memory.owned`、`runtime.rc`、`runtime.tracing`、`runtime.identity`、`numeric.math`、`numeric.float`、`platform.io`、`platform.process`、`concurrency.task`、`experiments.concurrency.par`、`lang.oop`、`lang.di`、`experiments.lang.lift`、`forbidden.gc` 与平台宿主代码。 |
| **示例与测试** | `examples/`、`Tests/` | 可运行的正反 `.ac` 示例、Lean 回归集（`Tests.lean`）与单项检验脚本（`Tests/Checks/`）。 |
| **基准与原始数据** | `bench/`、`bench/results/` | 单仓检查器与原生 C11 基准脚本，以及留存的原始 CSV 计时表。 |

---

## 3. `SHITalgebra` 在 Lean 4 里具体证明了什么

**SHITalgebra**（*Scoped Handoff and Invariant Transformation Algebra*）把槽位所有权、移交失效、共享与独占借用、分配器父子依赖、控制流汇合与循环、并发读写冲突准入及宿主能力写进了 Lean 4。

[公理审计脚本](theory/reference/AuditAxioms.lean)遍历 `SHITalgebra` 和 `SHITalgebra.Examples` 的 **260 个模块**，共计 **19,901 条声明**，其中 **8,923 条为定理声明**。统计包含 Lean 自动生成的条目。全库声明依赖的公理并集仅含 `propext`、`Classical.choice` 和 `Quot.sound`。出现其他公理（包括 `sorryAx`）时，审计会失败。脚本另行列出 `Accord.Acceptance.runSource_safe` 与 `Accord.Acceptance.runSource_error_safe` 的公理依赖，两者也只用到这三个公理。[Replay.lean](theory/reference/Replay.lean) 用于复核选定定理和示例求值。两条命令见第 6 节。

### 3.1 核心定理大白话对照表

| 你关心的问题 | 所在 Lean 文件 | 关键定理 | 实际证明了什么 |
| --- | --- | --- | --- |
| 槽位表检查与参考堆执行是否一致？ | `SHITalgebra/Core/Base/{Model,Soundness}.lean` | `project`、`simulation`、`check_iff_runs` | 从空状态出发，槽位表检查通过当且仅当参考堆执行成功。对满足 `NoFuture h` 的初始堆 `h`，模拟定理从 `project h` 开始比较。 |
| 移交后旧绑定会怎样？ | `SHITalgebra/Core/Owner/Owner.lean` | `move_iff`、`old_name_rejected`、`relay_move` | 移交使旧绑定在后续操作（`read`、`write`、`move`、`free`）中失效；但重新绑定同名新资源仍然合法。 |
| 通过 `E.check` 到底保证什么？ | `SHITalgebra/Core/E/Check.lean` | `E.safe_prefix`、`E.closed`、`E.core_iff`、`E.block_iff` | 每个有限执行前缀都资源安全，正常退出时没有残留活槽；对整槽直线块，“通过 `E.check`”和“运行安全且清理干净”完全等价。 |
| 哪些条件足以保证替换片段后准入判定不变？ | `SHITalgebra/Derived/Algebra/{CheckEquivalence,ParallelAdmission,ScopeExit}.lean` | `SameCheck.iff_at`、`SameCheck.loop`、`Parallel.footprint_iff`、`SameAdmission.parallel` | 顺序、分支与循环上下文在 `SameCheck` 下保持判定。并发块另有一组充分条件。在前后代码固定时，只要两侧各自的访问集 `touch` 和写入集 `writes` 保持不变，且新旧交错各自满足 `Shuffle`，准入判定就不变。此结论仅涉及准入。 |
| 八条整槽检查在什么条件下缺一不可？ | `SHITalgebra/Derived/Algebra/Irredundance.lean` | `sound_iff`、`SlotCheck.closed_iff`、`SlotCheck.prefix_differs` | 在固定名字环境（`put`、`transfer`、整槽直线块）模型下，八条检查缺一都会放过不满足 `ClosedRun` 的程序。若保留活槽表并要求成功闭合，省去创建时的槽空闲检查不改变最终接受集合，但会改变前缀判定。 |
| 分支与循环何时直接通过，何时可在改写后通过？ | `SHITalgebra/Derived/Algebra/{PathComplete,DelayJoin,LoopBoundary}.lean` | `SHITalgebra.E.Paths` · `direct_iff`、`normalize_iff`、`certified`、`single_round` | 原程序 `p` 直接通过当且仅当 `Closed p ∧ Joins true Frame.start p`。改写后的 `normalize p` 通过当且仅当 `Closed p ∧ Joins false Frame.start p`。在后一条件下，`certified` 还证明改写后的完整指令序列与原程序路径对应。`single_round` 给出循环回边恢复同一帧的必要条件。 |
| 朴素名字查找最坏有多慢？ | `SHITalgebra/Derived/Algebra/CheckCost.lean` | `upper`、`accepted_upper`、`tight_all`、`tight_accepted` | 对长度为 $m$ 的指令块，未索引函数式环境的最坏查找总步数在任意块上为 $m(m-1)$（$m \ge 1$），通过检查的块为 $(m-1)^2$（$m \ge 2$），并给出同时达到查找上界和历史深度峰值 $m$ 的输入族。 |
| 索引版检查器和旧规格结果一样吗？ | `SHITalgebra/Core/Owner/Owner.lean` | `Owner.Indexed.lower`、`lower_eq` | 一样：段内索引查找对所有输入返回与参考函数式版本完全相同的结果（速度提升由实测得出）。 |
| 真实 Accord 源码执行和 `E` 怎么连起来？ | `Accord/Proof/Acceptance.lean` | `executeCode_safe`、`interpret_safe`、`runSource_safe` | 在参考解释器中成功执行 `main` 时，该帧实际执行路径的整槽回放（调用处记录交接、不拼入子调用内部指令、允许重选创建槽）必通过 `E.check` 且闭合。 |
| 如果程序跑到一半报错中断（OOM / 步数耗尽）呢？ | `Accord/Proof/PrefixSafety.lean` | `Drive.Failure.unique`、`runSource_error_safe` | 区分静态拒绝、帧内中断与帧执行完毕后的入口错误。若在帧内中断，已完成操作序列唯一，其整槽回放的每个前缀均满足 `Owner.SafeRun`，但部分资源可能仍存活。 |

按问题查找所有模块与反例的完整目录见 [docs/theory/Guide.md](theory/Guide.md)。

---

## 4. 证明引导的优化与 C11 后端

[C11 后端](../Accord/Backend/C11.lean)可为已支持的纯计算与本地资源程序生成独立的 C11 源码。原生构建用 `--host` 绑定用户提供的 C 适配器。参考解释器通过声明中的 `mock` 模拟外部调用，调用缺少模拟实现时报告 `UNBOUND_FFI`。例如，[输入示例](../examples/ffi-generated.ac)在解释器中返回 `42`。原生多线程任务依赖平台线程支持。

早期基线显示，朴素 C11 输出的主要开销来自通用值装箱（`ac_value`）、循环内重复校验缓冲头、多线程共享大记录的原子引用计数争用，以及阻断 Clang 向量化的逐次溢出与 NaN 检查。

[优化模块](../Accord/Optimization/)包含局部数学引理和识别、改写代码的实现。下表分别列出证明所需的前提以及通过对照测试检验的变换。

| 优化方向 | Lean 文件 | 核心局部引理与明确范围 | 运行时省下了什么 |
| --- | --- | --- | --- |
| **栈帧压缩与冗余引用消除** | `C11Frames.lean`、`C11Transfer.lean`、`C11Snapshot.lean` | `selfStore_eq`、`schedule_safe`、`schedule_eq`、`read_pack` | 压缩栈帧（`Frames.compact` 由对照测试覆盖；`C11Transfer` 引理覆盖局部自赋值与移交调度）、减少多余增减持，紧凑打包标量快照。 |
| **缓冲访问融合与紧凑循环视图** | `C11BufferAccess.lean`、`C11DenseLayout.lean`、`C11LoopView.lean` | `fuse_eq`、`certified_path`、`lookup_eq`、`reuse_eq` | 在布局不变量成立的循环中，把紧凑向量的步长与头部检查提到循环外只查一次。 |
| **下标界限与返回槽局部化** | `C11Bound.lean`、`C11LoopBound.lean`、`C11ResultSlot.lean` | `eligible_access`、`certified_dispatch`、`exactly_once`、`output_eq` | 在已识别的扫描范围内消去逐元素下标检查，并把热循环里的复合返回槽留在局部。 |
| **入口预检线性增长** | `C11Growth.lean`、`C11LoopGrowth.lean` | `run_covered`、`dispatch_eq`、`checked_eq`、`rounds_le`、`Budget.guard_eq` | 在自然数域、固定非负增量 $\delta$、每元素至多更新 $n$ 次前提下，`C11Growth` 证明入口检查 $x + n\delta \le \mathrm{MAX}$ 成立即可省略内层逐次溢出检查（预检失败回退原受检循环以保持报错顺序）。`C11LoopGrowth` 的循环识别与改写由对照测试检验。 |
| **整数区间、浮点值域与计数器** | `C11Interval.lean`、`C11RecordRange.lean`、`C11FloatRange.lean`、`C11Counter.lean`、`C11CheckedAdd.lean`、`C11SignedDiv.lean` | `bounds_sound`、`initial`、`advance`、`canonical_eq`、`checkedI64_eq`、`add_safe`、`signed_eq` | 跨结构体更新与循环计数器传播整数区间；在显式舍入假设下（`C11FloatRange.lean`）消去多余 NaN 规范化与 `f64 → i64` 范围检查。 |

---

## 5. 历史实测数据

下列耗时与工作集数据来自归档的 [`bench/results/`](../bench/results/)。测量环境为 **Windows x64（AMD Ryzen 9 9950X）**、Lean 4.36.0、Clang 23.1.1（`-std=c11 -O2`）与 LLD。耗时取预热后正式轮次的中位数。历史对照使用的开发仓库版本见[基准说明](../bench/README.md)。第 5.2 节的指令计数来自对生成汇编的检查。

### 5.1 索引版检查器提速（`bench/results/71-names.csv`）

通过 `lake exe checkNames` 实测（预热后五轮每块中位纳秒数）。其中 $n$ 是移交次数（`move` 块共 $n + 2$ 条指令，`leak` 块共 $n + 1$ 条指令）。在 `SHITalgebra/Core/Owner/Owner.lean` 中，长度不超过 8 的短块沿用原未索引路径。

| 用例 | 移交次数 $n$ | 参考实现（`original`） | 索引版（`current`，由 `lower_eq` 证结果相等） | 提速 |
| --- | ---: | ---: | ---: | ---: |
| `move`（单资源连续移交链） | 16 | 5,457 ns | 2,553 ns | 2.14× |
| `move` | 64 | 70,004 ns | 11,225 ns | 6.24× |
| `move` | 128 | 272,328 ns | 24,693 ns | 11.03× |
| `move` | 256 | 1,066,775 ns | **55,843 ns** | **19.10×** |
| `leak`（应拒绝的泄漏链） | 256 | 1,159,612 ns | **55,793 ns** | **20.78×** |

近似线性增长是上述单资源长链样本的实测趋势。在同一份 CSV 的 `grow` 用例中，$n$ 表示同时存活的绑定数峰值。峰值从 128 增至 256 时，索引版耗时从 `287,162 ns` 增至 `1,173,325 ns`。

### 5.2 原生 C11 微基准对照手写 C

#### A. 整数扫描（`bench/IntegerScan.ac` 对 `bench/IntegerScan.c`，2,048 × 524,288 ≈ 10.7 亿次更新）

- **第一步 · 返回槽局部化（`bench/results/78-long.csv`，开发版 `90118fc → d741d88`，16 轮交错，校验和 `1075837952`）：**
  - 优化前 Accord：`1970.98 ms`
  - 优化后 Accord：**`218.89 ms`**（**提速 9.00×**，与带溢出检查手写 C `217.16 ms` 只差 **0.8%**）
  - 手写 C（无溢出检查）：`119.76 ms`
- **第二步 · 入口预检线性增长（`bench/results/79-long.csv`，开发版 `d741d88 → 88b613b`，24 轮交错）：**

| 版本（`79-long.csv`） | 墙钟耗时中位数 | 峰值工作集 | 校验和 |
| --- | ---: | ---: | ---: |
| Accord（`before`：`d741d88`） | 220.36 ms | ~4.4 MiB | `1075837952` |
| **Accord（`after`：`88b613b`，入口预检快路径）** | **98.95 ms** | ~4.4 MiB | `1075837952` |
| 手写 C（`checked`，`-DCHECKED`） | 218.41 ms | ~4.4 MiB | `1075837952` |
| 手写 C（`hand`，不查溢出） | 120.86 ms | ~4.4 MiB | `1075837952` |

在该次构建中，向量化后的内层循环使用四条 `psubq` 指令，**每轮处理 8 个元素**。新版 Accord 的速度为上版的 `2.23` 倍。Clang 也对无溢出检查的手写 C 做了向量化，`98.95 ms` 与 `120.86 ms` 之间的差距尚未确定具体成因。入口预检失败时，程序回退到原受检循环。

#### B. 混合浮点与四字段结构体更新（`bench/Cells.ac` 对 `bench/Cells.c`，1,024 × 12,288 次更新）

取自 `bench/results/82-cells.csv`（开发版 `88b613b → e3548d4`，30 轮交错，校验和 `579154054`）：

| 版本（`82-cells.csv`） | 墙钟耗时中位数 | 校验和 |
| --- | ---: | ---: |
| Accord（`before`：`88b613b`） | 47.36 ms | `579154054` |
| **Accord（`after`：`e3548d4`）** | **40.05 ms** | `579154054` |
| 手写 C（`hand`：`Cells.c`） | 40.36 ms | `579154054` |

中位耗时下降 `15.4%`，与手写 C 样本中位数相差约 **0.76%**（未做正式统计等效性检验）。

### 5.3 堆审计、多线程 SQL、增量生成与三个外部大项目

- **受审计的负载退出时无跟踪分配残留（`bench/results/57-heap.csv`）：** `bench/HeapAudit.h` 只追踪经插桩的 C 翻译单元内的直接堆分配。`57-heap.csv` 全部 20 行（`godhood`、`cells`、`cells-c`、`sql-1`、`sql-8`、`audio`、`scene`、`soft1`、`soft8`、`hard8` 在两版中的结果）均满足 **`alloc == free`**，并通过零残留审计门槛。紧凑向量使光栅化堆请求峰值下降 `6.7×`（`623.0 → 92.6 MiB`），SQL 下降 `18.7×`（`247.7 → 13.3 MiB`），光追下降 `81×`（`112.0 → 1.38 MiB`）。
- **八线程 SQL 扫描。** 两轮实验使用各自的基线。
  - **第 73 轮（[`73-samples.csv`](../bench/results/73-samples.csv)）。** 减少共享记录上的原子增减持操作后，耗时中位数从 **`1141.55 ms` 降至 `413.06 ms`**。
  - **第 74 轮（[`74-sql.csv`](../bench/results/74-sql.csv)）。** 调整缓冲区访问、内部链接与算术辅助函数后，耗时中位数从 **`453.86 ms` 降至 `392.53 ms`**。[引用计数插桩](../bench/SqlTransfers.ps1)另用单线程运行，不计入上述耗时。
- **增量生成 C 代码。** 在 `mini-http` 和 `live-synth` 中各修改一个常量后，常驻编译器复用未变模块与函数，生成 C 源码的耗时中位数从约 `72–74 ms` 降至 `12–13 ms`（[`65-samples.csv`](../bench/results/65-samples.csv)）。Clang 编译生成的单个 C 文件另需约 `390–640 ms`。仅对 `mini-http` 另做了完整构建测试，修改后生成新 EXE 的耗时中位数从普通构建的 `543.70 ms` 降至常驻构建的 `496.96 ms`（[`65-native.csv`](../bench/results/65-native.csv)）。
- **三个较大外部项目的中性结果（`bench/results/82-builds.csv`、`82-asm.csv`、`82-samples.csv`、`82-repeat.csv`）：** 在 `mini-sql`、`audio-dsp` 和 `parallel-raytracer` 上，`82-builds.csv` 记录静态调用点共减少 39 处受检加法、1 处受检减法与 2 处浮点规范化；`82-samples.csv` 与 `82-repeat.csv` 的 **268 次运行**（含 240 次正式计时及 28 次校验/预热，部分为预期失败）均符合预期，但**三个指定负载未观察到稳定的整体加速**。这三个外部工程与夹具未随本仓库分发（见 [bench/README.md](../bench/README.md)）。

---

## 6. 复现指南

先构建并审计两个库，再用原生测试核对当前编译器的输出。历史性能对照可用归档数据复算。

### 准备环境
- 用 `elan` 安装 [lean-toolchain](../lean-toolchain) 指定的 Lean `v4.36.0`
- 原生 C11 校验与基准脚本面向 **Windows x64**，需 **PowerShell 7.4+**、Visual Studio C++ 工具与 Windows SDK，并在 **x64 Developer PowerShell** 中运行（Clang 与 LLD 随 Lean 自带）

### 1. 构建两个库、审计公理并复核选定定理
```sh
lake exe cache get Mathlib.Data.Set.Basic Mathlib.Algebra.GroupWithZero.Defs
lake build
lake build accord checkBench checkNames
lake env lean docs/theory/reference/AuditAxioms.lean
lake env lean docs/theory/reference/Replay.lean
lake exe accord --trace examples/move.ac             # 返回 42，跟踪中出现一次 F b
lake exe accord --check examples/invalid/moved.ac    # 预期非零退出并报 MOVED
```

### 2. 复验当前版本的原生输出、校验和与单仓基准（Windows x64）
```powershell
lake exe accord --native examples/godhood.ac          # 预期输出 42
lake env lean --run Tests/Checks/CheckProjection.lean
lake env lean --run Tests/Checks/CheckC11.lean
lake env lean --run Tests/Checks/CheckTasks.lean
lake exe checkNames

$cli = (Resolve-Path .lake/build/bin/accord.exe).Path
$out = Join-Path $env:TEMP ("accord-verify-" + [guid]::NewGuid().ToString("N"))
pwsh -NoProfile -File bench/Run.ps1 -OutDir "$out/base" -Rounds 1
if ($LASTEXITCODE) { throw 'Baseline checks failed' }
pwsh -NoProfile -File bench/CellsCompare.ps1 -Before $cli -After $cli -OutDir "$out/cells" -Rounds 1
if ($LASTEXITCODE) { throw 'Cells failed' }
pwsh -NoProfile -File bench/CellsCompare.ps1 -Before $cli -After $cli -OutDir "$out/int" -LongIntegerScan -Rounds 1
if ($LASTEXITCODE) { throw 'IntegerScan failed' }
```

`bench/Run.ps1` 运行 `godhood`、短 `Cells` 与 `Cells.c`。将当前 `$cli` 同时传入 `-Before` 和 `-After` 用于核对当前版本的正确性与校验和（短 `Cells` 为 `783446508`，长 `Cells` 为 `579154054`，长 `IntegerScan` 为 `1075837952`）。

### 3. 复算历史对照
用 `bench/results/` 中的历史 CSV 即可复算中位数。要重新测量，请另备各版编译器及配套的源码、标准库和脚本。[基准说明](../bench/README.md)列出了复测较大负载所需的外部项目。

用当前编译器复测旧项目时，请在 `.ac` 和 `.ach` 文件的副本上改用[括号调用语法](language/README.md#参数组与调用)，并更新导入路径。请保留原件供历史复测，原始校验和仅适用于未经修改的文件。

---

## 7. 哪些证明了，哪些还没证明

1. **Lean 已经证明的部分：**
   - 形式化模型 `E` 上的资源安全、退出闭合、查找复杂度紧界，以及固定整槽直线块模型中八条核心规则的不可冗余性（`SHITalgebra`，260 个模块、0 `sorryAx`、仅标准三公理）。
   - 参考解释器成功执行 `main` 时，该帧实际执行路径的整槽回放通过 `E.check` 且闭合（`Accord/Proof/Acceptance.lean`）；若在帧内中断，已完成操作序列的整槽回放每个前缀满足 `Owner.SafeRun`，但部分资源仍可能存活（`Accord/Proof/PrefixSafety.lean`）。
   - `Accord/Optimization/` 下各优化条件在显式前提下的局部数学性质。
2. **Lean 还没有证明的部分：**
   - 从 Accord IR 经 C11 到机器码的完整编译链仍缺少端到端证明，涉及增长循环识别器（`C11LoopGrowth.lean`）、栈帧压缩（`C11Frames.lean`）、发射器（`Accord/Backend/C11.lean`）、C 运行时头文件、Clang/LLD 与原生线程交错。`CheckProjection.lean` 复查资源投影，`CheckC11.lean` 对照解释器与原生结果，`CheckTasks.lean` 检验选定的线程行为，`HeapAudit.h` 追踪经插桩的分配。
3. **外部 C 宿主代码属于信任前提：** 传给 `--host` 的 C 文件须由调用方信任；`--allow IO`、`--allow Thread` 等权限标志只管静态准入，无法沙箱隔离任意 C 代码。
4. **实验原型状态：** 标准库、报错提示与非 Windows 基准脚本仍在演进。历史 CSV 中涉及的外部多文件工程未打包进本次归档快照，已在 [bench/README.md](../bench/README.md) 标明。

---

## 8. 许可证与引用

本项目采用 **BSD 3-Clause 许可证**（[LICENSE](../LICENSE)）。机器可读引用元数据见根目录 [CITATION.cff](../CITATION.cff)。
