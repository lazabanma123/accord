# SHITalgebra 与 Accord

第一次读库，建议从 [Move 后为什么不能再用旧名字](Guide.md#从问题找到定义定理和反例) 开始。要运行 Accord 源码，先看[构建命令](../../README.md#构建与验证)和[参考解释器](../language/README.md)。

## E 能保证什么

[SHITalgebra](../../SHITalgebra.lean) 定义资源模型、检查器 E 和相关推论。[Accord 的解释器](../../Accord/Interpreter.lean) 检查并执行源码。[L1 资源可靠性定理](../../Accord/Proof/Soundness.lean)只要求 `checkProgram` 成功。主过程和实际子调用的执行前缀与整槽回放[逐步对应](reference/Interpreter.md)。主过程主体完成时，主帧的名字和物理槽全部清空，分配额度恢复到入口值。两个只读形参可以借读同一物理对象。受检调用保留该对象的载荷、世代和子树。中断时，证明记录已经完成的前缀、停点和已进入的子调用。创建后、释放前耗尽步数仍可持有活槽。

[E.check](../../SHITalgebra/Core/E/Check.lean) 检查闭合片段和宿主授权。检查通过后，`E.safe_prefix` 保证模型中每个可观察的有限执行前缀满足资源约束，`E.closed` 保证完整退出时没有活槽。只检查整槽程序时用 `E.Program.check`。

在仓库根目录完成 `lake build` 后，用 `lake env lean --stdin` 运行下面的代码。两次都获得了授权，第二个程序仍然会因遗漏清理被拒绝。

```lean
import SHITalgebra.Core
open SHITalgebra

#guard (E.check [5] (.request 5)).isSome
#guard (E.check [5] (.seq (.request 5) (.part (.core (.block [.create 1 1 0]))))).isNone
```

## 按问题查证明

| 想了解什么 | 阅读入口 |
| --- | --- |
| E 的判定和授权条件 | [统一入口与顺序核心](reference/Checking.md) · [分配依赖与清理顺序](reference/Dependencies.md) |
| 安全程序能否被 E 接受 | [直接检查与延后汇合](reference/Checking.md#直接检查与延后汇合) · [循环反例](../../SHITalgebra/Examples/PathComplete.lean) |
| 可以删哪些检查，检查有多贵 | [规则独立性](reference/Checking.md#整槽检查中哪些条件可以省去) · [查询紧界](reference/Checking.md#名字查询的代价) |
| 怎样优化移交检查 | [段内索引](../../SHITalgebra/Core/Owner/Owner.lean) · [原生对照](../../bench/CheckNames.lean) |
| 为什么移交后旧名失效 | [所有权与世代](reference/Ownership.md) · [借用与区间](reference/Borrowing.md) |
| 如何处理分支、循环和返回 | [控制流](reference/Control.md) · [调用栈](reference/Stack.md) · [函数与递归](reference/Calls.md) |
| 何时能保证原实例归还或整批写入 | [附加契约与分配器示例](reference/Contracts.md) |
| 构造失败后由谁清理 | [错误与交接](reference/Results.md) · [聚合值与替换](reference/Aggregates.md) |
| 底层存储与并发 | [分配器与标量](reference/Storage.md) · [动态容器与视图](reference/Containers.md) · [任务与通道](reference/Concurrency.md) |
| L1 怎样投影到 E | [词法片段](reference/Lexical.md) · [调用与递归](reference/L1Calls.md) · [统一顺序入口](reference/Sequential.md) · [闭合程序](reference/Programs.md) |
| 并行程序怎样降级 | [并行返回与任务](reference/Parallel.md) · [循环、交错和流水线](reference/Pipelines.md) |

[库导览](Guide.md)按模块列出定义、推论和反例。[复核记录](reference/Verification.md)提供批量复现命令、预期结果和证明边界。独立 L1 模型接收已解析的输入，源码解释器的实际检查路径见 [Accord.IR.Flow](../../Accord/IR/Flow.lean)。
