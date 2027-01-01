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

### 词法借用怎样接入执行证明

[路径可达性](../../Accord/Proof/SlotPath.lean)的 `inspect_reaches` 给出每一步实际使用的下标、已构造的元素和字段。沿路径继续下降需要当前项有子树。[读取证明](../../Accord/Proof/StorageSafetyBounds.lean)的 `inspection` 由执行成功和当前权限推出宿主仍活跃，结果来自相应槽位，树、堆、所有者环境与剩余分配额度保持不变。

独占交接只对装有实际所有者的整格执行。[交换](../../Accord/Proof/ElementAccess.lean)和[取出](../../Accord/Proof/ElementTransfer.lean)分别证明受保护的标记保持、借入的根不是空置列。即使元素为 `None`，外层仍有封箱，内部无效的载荷列继续按枚举规则检查。普通元素操作沿用原有检查。

读取与交接的安全证明接入同一个 `Accord.Run.Safety.runSource_sound`。另有独立的 [`slot_roundtrip`](../../Accord/Proof/SlotPath.lean) 核对数组操作本身。对任意有效下标，先换到末尾再取出，得到的正是原位置的元素。把新元素追加到同一前缀再交换回去，结果等于只改这一格，其他元素和顺序均保持。

[单源借用出口](../language/README.md#单源借用出口)在进入原有词法借用检查之前展开。[路径引理](../../Accord/Proof/LoanPaths.lean)直接使用前端的定义。`accepted` 和 `forward` 证明接受的来源标记与权限、槽数及下标数相符，并约束转交次序。`register_preserves` 保证登记路径时已有编号仍然有效。`columns_roundtrip` 保证补齐分支宽度不改变标签和有效下标列。这些局部性质不包含整个前端重写的语义等价。展开所得程序仍需通过原有 L1 检查。

定理覆盖检查通过的 L1 参考执行，未把源码到 IR 的逐值等价、容器业务逻辑或 C11 生成代码的正确性作为已证结论。[解释器与 Clang 对照](../../Tests/Checks/CheckVecRecords.lean)另行核对退出后的值和清理次数。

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
