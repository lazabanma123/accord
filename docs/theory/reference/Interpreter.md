# 解释器的跨帧资源证明

入口在 [SourceSound.lean](../../../Accord/Proof/SourceSound.lean)。这里讨论 L1 参考解释器。它对通过检查的同一份 `Procedure.code` 求值，E 对同一条实际路径的 `Op.effects` 做整槽回放。

| 实际结果 | 可以推出 |
| --- | --- |
| `runSource ... = .ok out` | `Acceptance.runSource_sound` 给出已授权程序、执行过的主过程及其子调用、结果整数和事件。堆配额恢复，主帧所有编号的名字与物理槽为空，容器表、等待义务、未激活列和值栈均已清空。 |
| `runSource ... = .error err` | `Acceptance.runSource_failure` 区分检查拒绝、缺少入口、执行中断和主过程结束后的出口拒绝。已经进入执行的路径仍有证明。 |

## 沿一次执行读证明

1. [procedure_sound](../../../Accord/Proof/ProcedureSound.lean) 按剩余调用深度归纳。每个真正进入的过程都属于同一组受检过程。主过程深度为 1，第 128 层仍有本帧证明。
2. [Walk](../../../Accord/Proof/FrameWalk.lean) 展开顺序、选臂、循环、跳转以及测试中的扣费。每个指令边界都可以将路径切为前后两段，两段在同一个实际帧相接。失败的指令另记在 `Stop`。被调过程已执行、归还失败时，父帧的完成前缀不包含这次调用。
3. `Paired.split` 在同一位置截断资源回放。一个计算指令可能对应零条或多条资源动作。前缀有 `Owner.SafeRun`，正常过程另有 `Owner.ClosedRun`。回放允许重新选择创建槽，擦去槽号提示后仍保留名字和动作次序。
4. [Route](../../../Accord/Proof/CallRoute.lean) 对直接调用和闭包应用分情况。真正进入子调用时，对任意替换的子执行函数，整步都等价于用它执行选中的过程和实际参数帧，再执行同一条返回路径。调用前的拒绝与仅保存部分应用都不依赖该函数。
5. [Tracked](../../../Accord/Proof/FrameState.lean) 记录实际帧的扫描范围与腾空历史。由[内存](../../../Accord/Proof/FrameMemory.lean)、[容器](../../../Accord/Proof/FrameStorage.lean)、[其余指令](../../../Accord/Proof/FrameStep.lean)和[跨帧返回](../../../Accord/Proof/FrameReturn.lean)共同保持。入口从空帧开始，证明不需要用户另给栈宽。

## 为什么要核对实际帧

`finish` 只扫描小于 `width` 的编号。人为构造宽度为 0、槽 2 仍有对象的帧，扫描就会通过。[反例和 finish_cleared](../../../Accord/Proof/FrameState.lean) 一起说明了为什么要从入口归纳所有可达帧。实际运行中，未激活的列可以在范围之外，首次接收对象时必须扩大范围。

[任意长度的混合参数](../../../Accord/Proof/MixedEntry.lean)按实际槽比较，允许两个共享参数借读同一对象。共享堆的调用成功返回时，未交出的活槽保持数据和世代。移交或新建且仍活跃的槽恰有一个接收名。独立堆调用须清空子帧。返回值可以携带已交接的资源，所以共享堆子帧的出口无需物理清空。

[子树清理](../../../Accord/Proof/TreeCleanup.lean) 对照实际工作表。深度为正的每个对象退还一个配额并消耗一步，标量与占位不计入。预算不足会得到 `LIMIT`。根对象另由 `memory` 处理。

## 验证边界

`Paired` 保证同一执行路径、指令切分与上述不变量。它没有断言每一时刻物理堆与 E 的槽表逐项相等。比如端口可以暂时移交证明责任，两个共享名字可以指向同一物理槽。中断前缀可以持有活对象，不承诺中断回滚。前端相对源码规范的语义保持、所有别名及容器内容的完整模拟、L2 宿主、真实外部调用、并行调度和 C11 生成正确性仍需独立论证。

## 复查

```sh
lake build
lake env lean docs/theory/reference/Interpreter.lean
lake exe accord --heap-limit 1 Tests/fixtures/return-activation.ac
lake exe accord --heap-limit 1 Tests/fixtures/iter-control.ac
lake exe accord --heap-limit 0 Tests/fixtures/iter-control.ac
```

[回归](../../../Tests/FrameSound.lean)随默认构建运行。公理检查应只列出 `propext`、`Classical.choice`、`Quot.sound` 的子集。三个解释结果依次为 42、42、−1。