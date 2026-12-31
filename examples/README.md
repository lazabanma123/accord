# 运行 Accord 示例

[构建](../README.md)后，在仓库根目录运行。将文件名换成下面任一示例即可，任务示例还需要 `--allow Thread`。

```sh
lake env lean --run Main.lean --trace examples/move.ac
lake env lean --run Main.lean --check examples/invalid/moved.ac
```

[移交](move.ac)返回 42。[反例](invalid/moved.ac)通过旧名字读取，检查器报告 `MOVED`，退出码为 1。

[只用现有原语能写到哪一步](primitives/README.md) · 强弱句柄、标记清扫、对象池、动态借用、暂停恢复与单槽交错反例。

[函数与方法](methods.ac)用计数器区分模块函数、关联函数、固有方法和接口扩展。[集合方法](collection-methods.ac)同时使用向量、哈希表和迭代器，两个例子都返回 42。

[括号调用](calls.ac)用两次 `tick(n)` 检验实参的求值顺序，再组合部分应用、匿名函数和连续方法调用，结果为 42。

[双参匿名函数](lambda.ac)捕获 `total`。两次调用分别提前返回和自然结束，每次都清理本次的 `term`。离开闭包作用域后读到 42。

## 标准库

运行 `lake exe accord --allow Audio --trace examples/release.ac` 查看[自动清理](release.ac)。结果为 42，替换和退出时各调用一次 `release`，仅第二次执行 `handoff`。[手动清理](invalid/release-manual.ac)应报 `RELEASE`。

[派生](derive.ac)自动生成 Copy 和 Eq。[反射](reflect.ac)在 L2 用 Vec 保存字段并生成访问函数。[静态方法复用](oop.ac)演示子类型覆盖和父类型转发。三个程序都返回 42。[不可复制的字段](invalid/derive-owned.ac)和[生成的二次移交](invalid/reflect-moved.ac)应分别报 `COPY` 和 `MOVED`。

[条件接口](interfaces.ac)通过 `std.core.eq` 比较可复制的整数对，返回 42。[堆对象对](invalid/copy-required.ac)可以移交，传入带 `restrict!(Copy, T)` 约束的函数则会报错。

[引入两个模块](stdlib.ac)后，用 `exchange` 移交对象，再用 `checked_add` 计算并匹配结果。程序返回 42。[重复独占](invalid/stdlib-alias.ac)在调用处报 `ALIAS`。

[泛型 Result](result.ac) 成功时返回 42。把 `update(a, false)` 改成 `update(a, true)`，失败时从 `Err` 的结构载荷取回原对象，读到 7。两条路径都能在 `--heap-limit 1` 下运行。

[逐项取得成功值](try-bind.ac) 用 `let x = source.try!();` 组合四个缓冲区。`--heap-limit 0` 至 `--heap-limit 3` 分别在第一至第四次申请时失败，均返回 -1。配额为 4 时返回 42。

[分配 Point](allocator.ac) 通过 `std.memory.owned` 申请并移交一个对象。用 `--heap-limit 1` 返回 42，改用 `--heap-limit 0` 返回 -1。[初始化后复用旧名](invalid/allocator-moved.ac) 在检查时报告 `MOVED`。

[嵌套资源](owned-audio.ac) 用两个槽运行返回 42，一个槽时返回 -1。[旧名反例](invalid/owned-moved.ac) 在打包后读取原值，报告 `MOVED`。[单链表](owned-list.ac) 在循环里创建三层所有权，再逐层解构求和。将末行 `sum(head)` 替换成 `42`，可以用 `--trace` 查看整棵树的清理顺序。

## 动态向量

[按列存储粒子](ecs.ac)用 `ecs!(Particle, Particles)` 生成逐字段的 `Vec`。更新一行后直接读位置列，结果为 42。参见[生成规则与失败回退](../docs/language/ecs.md)。

- [标量向量](vec.ac) 在 `--heap-limit 2` 下扩容并返回 42。改为 `--heap-limit 1` 时扩容失败，仍能取回原来的 35。
- [独占元素](vec-owned.ac) 演示扩容、弹出和作用域清理。用 `--trace` 查看各自的释放顺序。
- 用 `--check` 检查[重复使用已移入的名字](invalid/vec-moved.ac)和[局部 Arena 逃逸](invalid/vec-arena-escape.ac)，应分别报告 `MOVED` 和 `ARENA_ESCAPE`。

## 用宏接入 GC

[两次自增](godhood.ac)只写普通整数函数。运行 `lake exe accord --trace examples/godhood.ac` 可看到池中的两次加法和返回后的清扫。将 `--trace` 换成 `--native` 可用 Clang 运行，两种方式都返回 42。将头两条声明移到 `default.ach` 可为整个目录的入口启用这个实验。宏支持的直线 `i32` 程序和限制见[模块宏说明](../docs/language/README.md#用模块宏管理整数对象)和[展开测试](../Tests/Checks/CheckGodhood.lean)。

## 运行时原型

[共享头](runtimes/default.ach)导入 [std.runtime.rc](../stdlib/runtime/rc.ac) 和 [std.runtime.tracing](../stdlib/runtime/tracing.ac)。[Rc](runtimes/rc.ac)、[GC](runtimes/gc.ac) 和[两池共存](runtimes/mixed.ac)在解释和原生执行中都返回 42。Rc 可显式归还或随作用域自动归还，GC 需要指定根与清扫时机。

- [自动归还](counted-scope.ac)检查错池拒收、忽略增持结果和最后一份离开作用域后的弱句柄失效。
- [弱句柄](counted-weak.ac)在临时增持后检查计数恢复，归还给错误的池会拿回原句柄。
- [多根清扫](multi-root.ac)使用一个环、重复根和一个独立节点，验证错误根不会影响下一轮清扫。
- [并发容器](parallel-pool.ac)让两个任务各自复用一个槽并拒绝旧 ID。运行 `lake exe accord --allow Thread --native examples/parallel-pool.ac`。三例的指令检查见[资源投影测试](../Tests/Checks/CheckProjection.lean)，分配与释放次数见[原生回归](../Tests/Checks/CheckC11.lean)。

## 图与槽位复用

- [SlotMap](slotmap.ac) 在 `--heap-limit 1` 下复用空槽，旧 ID 返回 `None`。
- [Graph](graph.ac) 在 `--heap-limit 2` 下删除环中的一个节点并重新连边，返回 42。配额降到 1 时建图失败，返回 -1。
- 用 `--check` 检查[绕过图接口拆解字段](invalid/graph-private.ac)和[移交后使用原图](invalid/graph-moved.ac)，应分别报告 `GRAPH_PRIVATE` 和 `MOVED`。

## 共享句柄

- [新增的份额先退出](rc.ac)和[原件先退出](rc-return.ac)在 `--heap-limit 2` 下都返回 42。用 `--trace` 观察两次 `Call rc_settle` 和一次 `F value`。
- [使用已移交的原名](invalid/rc-moved.ac)和[提取内部凭证](invalid/rc-private.ac)应在 `--check` 时被拒绝。

## 本地模块

[本地包依赖](../docs/language/README.md#本地包依赖)用[编辑器入口](packages/editor/src/main.ac)、[Rope](packages/rope/src/text.ac) 和 [SumTree](packages/sumtree/src/summary.ac) 演示跨包导入。两段文本共含 41 个换行符，运行 `lake exe accord examples/packages/editor/src/main.ac` 得到 42 行。示例只合并计数。

[入口](imports/src/main.ac)通过 `import math.digits;` 调用[另一个文件](imports/src/math/digits.ac)公开的 `combine`。从仓库根目录运行 `lake exe accord --native examples/imports/src/main.ac` 得到 42。详见[导入规则](../docs/language/README.md#本地模块)。

[按模块选择加法](module-values/src/main.ac)用 `import!` 分别绑定 [full](module-values/src/math/full.ac) 和 [ones](module-values/src/math/ones.ac)。两者都声明了公开的 `add` 和私有的 `finish`。从仓库根目录运行 `lake exe accord --native examples/module-values/src/main.ac` 得到 42。

## 函数调用

[直接调用](bump.ac)把 `Owned(i32)` 交给函数，显式返回后写回原绑定。[自动归还与共享读取](resource-calls.ac)展示如何在函数内替换堆对象，并在后续调用中重复传入同一只读实参。运行方式见[解释器的函数约定](../docs/language/README.md#直接调用与自动归还)。

## 复合数据

可以对照[结构体移交](pair.ac)、[用 mut 归还字段并传播错误](update.ac)和[捕获堆对象的回调](capture.ac)。运行 `lake exe accord --trace examples/capture.ac`，观察 `mut` 连续写回 9 和 18，退出时交回 a，最后只有一次 `F a`。运行 `lake exe accord --check examples/invalid/capture-ref.ac`，应拒绝[保存借读形参](invalid/capture-ref.ac)并报 `CAPTURE_REF`。

## 复制与分配失败

[参数分组与 Copy 示例](groups.ac)展示如何返回闭包、一次传入同组参数和重复使用节点 ID。[分配失败示例](try-new.ac)可用 `--heap-limit 0` 触发错误分支。公开契约的导出和差异检查见[解释器说明](../docs/language/README.md#公开契约)。

## 特化与元编程

[依赖注入](inject.ac)用标准库宏把当前作用域的计数器传给 `step` 和 `bump`。执行 `lake exe accord --trace examples/inject.ac`，内层计数器更新到 7 后释放，外层继续累加到 42。详见[依赖注入宏](../stdlib/lang/di.ac)。

[目录前缀](modules/src/default.ach)中的模块宏为[主文件](modules/src/main.ac)提供带正数前提的 `square`。从仓库根目录运行 `lake exe accord --trace examples/modules/src/main.ac` 看到调用和返回，结果为 36。详见[目录源码前缀](../docs/language/README.md#目录源码前缀)。

[类型函数与查询](type-flow.ac)根据 `Copy` 选择 `T` 或 `Owned(T)`，并从后一个实参确定 `None` 的类型，返回 42。[歧义反例](invalid/ambiguous-type.ac)的两个类型参数选择都满足条件，必须报 `AMBIGUOUS`。

其他编译期示例包括[接口特化](specialize.ac)、[同布局的两个映射](hkt.ac)、[声明生成](generated.ac)和[按需编译期求值](staging.ac)。

## 外部契约

外部调用示例包括[模拟设备](ffi-device.ac)、[缓冲区注册](ffi-register.ac)和[回调](ffi-serial.ac)。在仓库根目录运行 `lake env lean --run Main.lean --trust examples/ffi-device.ac` 可查看自动清理需要信任的外部符号。

运行 `lake exe accord --allow Audio --host examples/hosts/memory.c --native examples/ffi-device.ac` 可观察 C 实现的打开、两次读取、一次写入与最后一次关闭。其他示例使用的 [C 适配器](hosts/)也需显式绑定。只运行可信的 C 文件。

## 任务

[泛型句柄](slot-handle.ac)和[普通槽交换](slot-swap.ac)分别演示句柄移交和独占写回。[任务借读期间交换](invalid/slot-busy.ac)会被拒绝。共享句柄下的原子交接目前只在 [Lean 实验](../SHITalgebra/Examples/Atomic.lean)中建模。

[双任务合并](par.ac)用 `std.experiments.concurrency.par` 的声明生成器定义 `both`。在仓库根目录运行 `lake exe accord --allow Thread --trace examples/par.ac`，可见两次启动后两次等待，随后写回并返回 42。当前解释器按确定性顺序模拟任务。

对比[两个任务共享读取](tasks.ac)、[移交输入](task-owned.ac)和[启动失败](task-failure.ac)。在仓库根目录运行 `lake env lean --run Main.lean --allow Thread --trace examples/tasks.ac` 可查看模拟调度中的启动和等待顺序。

用 `lake exe accord --allow Thread --native examples/par.ac` 启动真实线程。[线程测试](../Tests/Checks/CheckTasks.lean)会检查两个任务是否重叠执行。`tasks.ac`、`task-owned.ac` 也可直接替换文件名。带有额外启动策略的例子使用 `lake exe accord --allow Thread --host examples/hosts/admission.c --native examples/task-failure.ac`。将适配器的返回值从 1 改成 0 会拒绝第二个任务，程序等待第一个任务后输出 41。

## 逻辑契约

[泛型约束](contract.ac)使用 `std.lang.contract`，`checked_id(42)` 返回 42。[传入零的反例](invalid/contract.ac)在 `i32` 特化完成后因违反入口条件被拒绝。自定义模板见[解释器说明](../docs/language/README.md#自定义约束)。

检查器接受 [clamp 的三个出口](clamp.ac)，并拒绝[错误的严格下界](invalid/clamp.ac)。[正数谓词](positive.ac)同时用于运行时分支和编译期契约。可在仓库根目录运行 `lake env lean --run Main.lean --trace examples/positive.ac` 查看调用与清理。

[统一程序入口](../SHITalgebra/Derived/L1/L1UnifiedProgram.lean)接收已解析的程序。[L1 回归](../Tests/L1Parallel.lean)覆盖正常路径和拒绝用例。
