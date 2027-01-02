# 验证 Accord

从仓库根目录执行。`lake build` 会检查 [SHITalgebra 的回归](../Tests.lean)、[解释器与生成器的断言](Interpreter.lean)以及两个库的 Lean 模块。原生对照需要单独运行。

```sh
lake build
lake build accord
lake exe accord --check examples/move.ac
lake exe accord --check examples/invalid/moved.ac
```

最后一条应以非零状态退出，并报告 `MOVED`。它在不可达分支中读取移交后的旧名，用来区分静态检查和单次解释。

本仓测试只依赖 Accord。迁出的扩展在 `accord-boost/Tests/` 另外核对解释执行、包边界、资源投影和 Clang 结果。两边共用[整槽读写统计](RuntimeChecks.lean)。

## 专项检查

在 Windows x64 上，涉及 Clang 的命令请在安装了 C++ 工具和 Windows SDK 的 x64 Developer PowerShell 中运行。

| 要验证的行为 | 命令 |
| --- | --- |
| 局部借用与宿主冲突 | `lake exe accord examples/lexical-loans.ac` 返回 42，`lake exe accord --heap-limit 5 examples/lexical-loans.ac` 返回 22。`lake exe accord --check examples/invalid/loan-busy.ac` 应拒绝仍被独占的宿主，报告 `LOAN_BUSY` |
| 下标、越界、退栈与资源计数 | `lake env lean --run Tests/Checks/CheckVecRecords.lean` 比对解释器与 Clang，覆盖[嵌套循环](fixtures/loan-control.ac)、[可空载荷](fixtures/loan-variant.ac)、分配失败与提前归还。`lake env lean --run Tests/Checks/CheckLowerCache.lean` 核对换下标和换字段列的区别 |
| 单源借用、嵌套容器和封装 | `lake env lean --run Tests/Checks/CheckVecRecords.lean` 在解释器和 Clang 中复核[双层下标](fixtures/loan-matrix.ac)、[游标改变后保留下标](fixtures/loan-index.ac)、[不同出口](fixtures/loan-branches.ac)、[错误所有权](fixtures/loan-error.ac)、[哈希表](fixtures/loan-hashmap.ac)与[跨模块槽表](fixtures/loan-result/main.ac)。`CheckLowerCache.lean` 还验证换字段后调用者失效。 |
| 模块间转交与失败传播 | `lake exe accord --source-root Tests/fixtures/loan-result Tests/fixtures/loan-result/main.ac` 返回 42，加 `--native` 结果相同。解释执行时加 `--heap-limit 2` 返回 −3。 |
| 跨函数借读和嵌套独占 | `lake exe accord --heap-limit 16 Tests/fixtures/loan-matrix.ac` 用 16 个槽完成 135 次更新，返回 42。改成 15 时最后一次封箱失败，返回 −999。`CheckVecRecords` 另核对两条路径上的释放数 |
| L2 六种反射视图、局部别名、嵌套遮蔽、预算及 L1 擦除 | `lake env lean --run Tests/Checks/CheckViewLoops.lean` |
| 未激活的资源列经 mut 写回 | `lake exe accord --heap-limit 1 Tests/fixtures/return-activation.ac` 返回 42。`CheckC11` 对照分配和释放各一次 |
| 字段写回与提前返回 | `lake exe accord --trace examples/update.ac` 返回 9，两个对象各释放一次。`CheckC11` 另核对成功路径和失败前写入 |
| 嵌套字段与方法 | `lake exe accord --trace Tests/fixtures/copy-fields.ac` 返回 42，释放一次。重新匹配读取写回后的 Copy 载荷，右值对兄弟字段的修改仍在。`CheckC11` 对照原生结果，`CheckImports` 和 `CheckOpaque` 核对字段路径上的可见性 |
| 实参顺序、部分应用、匿名函数与方法链 | `lake exe accord examples/calls.ac` 返回 42。`CheckC11` 对照[连续移交](fixtures/calls-owned.ac)和[临时实参](fixtures/call-temporaries.ac)的返回值与清理次数。后者用 `--heap-limit 1` 也返回 42，覆盖写回、循环条件和三次独立清理 |
| 匿名函数的提前返回、自然结束与捕获归还 | `lake exe accord --heap-limit 2 examples/lambda.ac` 返回 42。用 `lake exe accord --trace examples/lambda.ac` 检查两次 `F term` 和一次 `F total` |
| 授权前的能力查看、严格授权、静态错误与缓存恢复 | `pwsh -NoProfile -File Tests/Checks/CheckInspect.ps1`（PowerShell 7.4 以上） |
| Str 别名、泛型传参、静态 UTF-8 字节数、非法转义、私有字段 | `lake env lean --run Tests/Checks/CheckText.lean` |
| [短路和字节](fixtures/short-circuit.ac) | `lake exe accord --trace Tests/fixtures/short-circuit.ac` 返回 42。四次可能的分配执行两次。改用 `--heap-limit 1` 也返回 42。类型错误、已移交资源和非法字节的反例见 [Interpreter.lean](Interpreter.lean) |
| [向量截短](fixtures/vec-truncate.ac)和[双向 UTF-8](fixtures/utf8-scalar.ac) | `lake exe accord --heap-limit 5 Tests/fixtures/vec-truncate.ac` 和 `lake exe accord --heap-limit 1 Tests/fixtures/utf8-scalar.ac` 都返回 42。`CheckC11.lean` 对照这两例和短路例的实际分配与释放次数 |
| [UTF-8 全量往返](fixtures/utf8-all-scalars.ac) | `lake exe accord --native Tests/fixtures/utf8-all-scalars.ac` 返回 42。检查全部 1,112,064 个 Unicode 标量的双向读取、区间校验和对代理项及 U+110000 的拒绝。解码不符时返回 `-1 - 码点`。只在 Clang 原生入口运行 |
| 整数显示、十进制解析和 OOM 后的前缀 | `lake exe accord Tests/fixtures/format84.ac`（42），追加 `--heap-limit 1` 到文件名前得到 −2 |
| 向量区间与整数极值 | `lake env lean --run Tests/Checks/CheckVecRecords.lean` 核对[左右重叠和扩容失败](fixtures/vec-ranges.ac)、[嵌套记录](fixtures/vec-range-record.ac)以及别名和 Move 反例。`lake env lean --run Tests/Checks/CheckC11.lean` 对照[九种整数及颠倒边界](fixtures/integer-limits.ac) |
| 哈希碰撞、Move 值与集合封装 | `lake env lean --run Tests/Checks/CheckHashMap.lean` 核对分配与清理次数、[扩容回滚、删除补位与逐行借改](fixtures/hashmap-move.ac)、[同键覆写和新键失败](fixtures/hashmap-rollback.ac)及非法复制和借用冲突。后一个用例单跑需 `--heap-limit 6` |
| 所有权交接与求值顺序 | `lake env lean --run Tests/Checks/CheckC11.lean` 对照[条件中的移交调用](fixtures/move-condition.ac)、[向量预留和移出](fixtures/vec-swap-remove.ac)、[独占值](fixtures/hashmap-owned.ac)与[可空值](fixtures/hashmap-option.ac)。`CheckVecRecords.lean` 另对照实时堆配额下的回滚 |
| 绑定匹配与自定义错误转交 | [自定义枚举](fixtures/match-binding.ac)返回 42，核对两次调用和提前返回。Lean 断言另测重复、漏臂、错误载荷和展开预算。`CheckProjection` 对照六处 `try!` 与显式匹配的 C 输出和五档配额下的轨迹 |
| 范围、闭包和向量映射 | `lake exe accord Tests/fixtures/iter86.ac`（42），[捕获反例](fixtures/iter86-busy.ac) 应报 `CAPTURE_BUSY` |
| 循环内匹配与跳转清理 | [嵌套匹配](fixtures/iter-control.ac) 在 `--heap-limit 1` 下返回 42，配额为 0 时返回 −1。`CheckC11` 核对四次申请、四次清理和首次申请失败 |
| 文件分块读取 | `lake env lean --run Tests/Checks/CheckProcess.lean` 用[实际读写程序](fixtures/process-read-some.ac)验证空文件、整块和跨块、短读、读错、分配失败与关闭。`lake env lean --run Tests/Checks/CheckTaskIO.lean` 验证两条独立文件流各读 4099 字节时各调用 6 次 `fread`（含 EOF），并拒绝同名外部函数 |
| Windows 文件、TCP 回环和单调时钟 | `pwsh -NoProfile -File Tests/Checks/CheckPlatform87.ps1` |
| 复合返回槽位的列顺序、资源载荷和循环边界 | `lake env lean --run Tests/Checks/CheckLoopBound.lean` |
| 任务封包、具名工作函数和结果接管 | `lake env lean --run Tests/Checks/CheckTypedTasks.lean` |
| 并行分段、工作线程重叠与提前返回 | `lake env lean --run Tests/Checks/CheckParallel.lean` |
| 标量数学与浮点任务 | `lake env lean --run Tests/Checks/CheckMath.lean`，新增[三角函数](fixtures/math89.ac)和[转换](fixtures/math89-num.ac)由 `CheckC11` 对照 |
| 函数、固有方法和接口扩展 | `lake exe accord examples/methods.ac` 和 `lake exe accord examples/collection-methods.ac` 都返回 42。`CheckC11` 对照 Clang 结果与清理次数 |
| 接口实现唯一性、泛型重叠和资源归属 | `lake env lean --run Tests/Checks/CheckCoherence.lean` |
| 标准库目录、项目源码根和导入可见性 | `lake env lean --run Tests/Checks/CheckImports.lean` |
| 本地路径依赖、同名模块、菱形去重、包和模块环、跨包权限与移交、私有 C 结构往返、切换别名及 C 名冲突 | `lake env lean --run Tests/Checks/CheckPackages.lean` |
| 模块别名、同名文件和旧路径拒绝 | `lake env lean --run Tests/Checks/CheckModuleValues.lean` |
| 修改目录前缀、包清单和传递依赖后的增量检查与恢复 | `lake env lean --run Tests/Checks/CheckIncremental.lean` |
| `parent!` 来源、自动归还、提前返回与跨模块调用 | `lake env lean --run Tests/Checks/CheckParentRelease.lean` |
| 降级与缓存 | `lake build` 运行[解释器回归](Interpreter.lean)，区分 `type_of(make(1))` 与实际调用工厂的堆根和清理事件。`lake env lean --run Tests/Checks/CheckLowerCache.lean` 比较普通编译和缓存编译的结果、诊断及复用数 |
| 直接调用的目标、签名、借读与独占、默认堆、写回变量、值栈、复合返回、出口交接名、单个结果的输入依赖、主帧资源交付限制以及循环和提前返回的栈检查 | `lake build Tests.CallEntry` 验证[手工过程](CallEntry.lean)在检查期被拒绝的原因，并直接执行同一份过程核对解释器的行为 |
| 嵌套调用、同槽别名、端口、占位、返回列和清理预算 | `lake build` 包含[跨帧回归](FrameSound.lean)（含调用、默认堆和本地读写的端口反例，移动源与目标、槽提示与名字的对照，嵌套捕获和部分应用反例，以及保持槽号与世代却改变缓冲区元素的手工指令）和[容器移交与反例](ElementSound.lean)。`lake env lean docs/theory/reference/Interpreter.lean` 打印[解释器定理](../docs/theory/reference/Interpreter.md)的公理依赖 |
| 容器与任务的实际名字 | `lake env lean --run Tests/Checks/CheckPresence.lean` 对照合法空箱、未绑定的箱子或缓冲区、缺少任务句柄或输入、父容器与字段重合。仅投影可闭合。缺失或重合的名字报 `RESOURCE_PRESENCE`，递归链表的 `None` 标签改为 `Some` 则报 `RESOURCE_INACTIVE`。装箱和追加缺少普通字段时报 `CALL_INPUT`，补上赋值后与正常链表、带有 `continue` 和 `break` 的资源替换循环均返回 42。另核对分错组的直接调用、动态入口、缺失条目和未被调用过程中的空槽访问。混合记录中，弹出已追加的活对象成功，先弹走普通值、交换尾部或追加空列再访问则拒绝 |
| 分配依赖与非活动分支 | 同一入口检查 `child` 两端缺失或为空、共享子块、同名两端与合法登记轨迹。另核对 `inactive` 的缺失名字、正常空列与错误标注活对象 |
| 分配额度 | `lake env lean --run Tests/Checks/CheckQuota.lean` 对照正常拆箱、预算恰好用满和差一份时的 OOM。手写 IR 把普通对象交给 0 号名字，绕开复核后漏退一份额度，复核时报 `RESOURCE_ROOT` |
| 聚合交接 | `lake env lean --run Tests/Checks/CheckAggregateSafety.lean` 验证同槽借读、字段权限、嵌套对象、装箱标签和不同分配额度 |
| 底层存储 | `lake env lean --run Tests/Checks/CheckStorageSafety.lean` 核对对齐、游标、配额、数组边界和有符号字段打包 |
| 词法块与分支移交 | `lake exe accord Tests/fixtures/scope-transfer.ac` 返回 42。`lake env lean --run Tests/Checks/CheckFrames.lean` 对照借用成功和越界两条路径，Clang 分配和释放各三次。`lake build` 另验两次 `Release`、移交后访问、分支不一致和循环回边 |
| 共享形参与写回 | `lake env lean --run Tests/Checks/CheckFrames.lean` 用 Clang 对照[二次转借](fixtures/reborrow.ac)，返回 42，分配和释放各两次。`lake build` 另测子帧除零和独占重叠拒绝 |
| 闭包进入与清理 | `lake exe accord --trace Tests/fixtures/apply-frame.ac` 返回 42，分配并释放一次。`CheckProjection` 另验除零。[手写 IR](CallEntry.lean)区分捕获不足、目标缺失、错误出口和非函数值 |
| 经过写回、分支和循环的标签 | `lake exe accord Tests/fixtures/active-control.ac` 返回 42。`CheckProjection` 篡改标量写回位置、循环条件和循环体，三者都会在解释器归还时报错，整表复核均在执行前拒绝 |
| 内层循环与外层向量换绑 | `lake exe accord Tests/fixtures/active-loop-rebind.ac` 返回 42。`CheckVecRecords` 对照提前返回、跳转与分配失败。`lake build Tests.CallEntry` 把内层换入的有效值改为空列，确认外层下一轮的读取被拒绝 |
| 标量与固定槽 | `lake env lean --run Tests/Checks/CheckOperandSafety.lean` 对照同栈高的标量和记录，检查 `RESOURCE_INPUT`，篡改标签、字段与结果位置，核对捕获顺序、多级回调转交、循环条件中的间接调用、闭包返回、两臂合并及第二轮创建时的实际载荷 |
| 未等待的任务 | `lake env lean --run Tests/Checks/CheckTaskSafety.lean` 验证共享输入的双重借读、跨帧转交、三种伪造摘要和六种提前操作。六种提前操作都在整表复核时报 `RESOURCE_TASK` |
| 整槽执行条件 | `lake build Tests.FrameSound` 覆盖同一任务表下移交句柄与移走输入、零配额复制占位与活对象、固定槽冲突与动态另选、缺少标量、清理子树的步数边界 |
| 整槽载荷 | `lake build Tests.CallEntry` 验证直接空读写、反序实参写回及篡改摘要。只把第一个形参置空后，实参 2 的读写报错，实参 1 仍可用。提前返回和循环移动的反例仍分别定位到 1 和 2。`CheckProjection` 另计实际含整槽读写的过程（本仓至少 119 个），要求所有过程的未决清单均为空 |
| 复合结果和直接调用 | `lake env lean --run Tests/Checks/CheckProjection.lean` 核对所有正例的实参和返回行。[嵌套结果](fixtures/active-nested.ac)和[自定义枚举](fixtures/active-reversed.ac)各返回 42，均只交出一次有效资源。改写内层标签的手写 IR 在旧检查下运行报错，整表复核报 `RESOURCE_RETURN`。对未激活列读写的两段手写 IR 均报 `RESOURCE_INACTIVE` |
| 实参顺序和单个资源结果 | 同一检查运行[夹在整数之间的枚举](fixtures/active-argument.ac)和[直接返回有效列](fixtures/active-exit.ac)，覆盖补值和移交两臂。去掉或伪造标签、漏报实参或返回行均须被拒绝 |
| 最终过程与资源投影 | `lake env lean --run Tests/Checks/CheckProjection.lean` 核对指令映射、共享形参和结果权限以及[端口前提](../docs/theory/reference/Interpreter.md#怎样核对端口前提)，对普通形参和空帧分别检查。[解释器回归](Interpreter.lean)另检查 `Vec(Owned(i32))` 的实际交接、缺失和多余的槽号、跨两层重复转借 |
| 解释结果、Clang 输出与资源清理 | `lake env lean --run Tests/Checks/CheckC11.lean` |
| 外部调用和适配器记录 | `lake env lean --run Tests/Checks/CheckHost.lean` |
| 循环计数器的溢出检查 | `lake env lean --run Tests/Checks/CheckCounter.lean` |
| 数学模型的公理依赖和示例求值 | `lake env lean docs/theory/reference/Replay.lean` |

[Checks](Checks/) 中的脚本按主题单独运行。部分平台、设备和外部项目测试需要额外参数或输入，见各脚本头部说明。用于测试的源码和宿主在 [fixtures](fixtures/)。实验计时另见[复现说明](../bench/README.md)。
