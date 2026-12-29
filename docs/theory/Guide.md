# Lean 库导览

想知道 Accord 今天会不会拒绝一段源码，先看[解释器的资源投影](../../Accord/IR/Flow.lean)。想知道 E 对一个已组装的程序保证什么，先看 [E](../../SHITalgebra/Core/E/Check.lean)。想查某条规则为什么成立，从下面的问题找起。证明前提和运行记录另见[工程说明](README.md)。

[查定理](#从问题找到定义定理和反例) · [查模块](#按主题查模块) · [试用 Lean](#如何查一个定理) · [新增定义](#新定义放在哪里)

## 选一个入口

| 现在要做的事 | 导入 | 从哪里读 |
| --- | --- | --- |
| 看 E 如何判定一份输入，成功后能保证什么 | [SHITalgebra.Core](../../SHITalgebra/Core.lean) | [E.check](../../SHITalgebra/Core/E/Check.lean) 组合闭合片段和授权。[E.Program.check](../../SHITalgebra/Core/E/Program.lean) 只检查整槽程序 |
| 用已经证明的性质比较程序，或查看 L1 投影 | [SHITalgebra.Derived](../../SHITalgebra/Derived.lean) | [Models](../../SHITalgebra/Derived/Models.lean) 汇总扩展模型与 L1 投影。[Action](../../SHITalgebra/Derived/Algebra/Action.lean) 研究变换的组合 |
| 找到促使我们加一条限制的具体程序 | [SHITalgebra.Examples](../../SHITalgebra/Examples.lean) | [Join](../../SHITalgebra/Examples/Join.lean) 构造相同槽位、不同父节点的两臂。[Loop](../../SHITalgebra/Examples/Loop.lean) 用同一个反例说明嵌套循环的限制 |
| 核对实现有没有改变已知结果 | [Tests](../../Tests.lean) | [Owner](../../Tests/Owner.lean) 核对旧名失效。[Assembly](../../Tests/Assembly.lean) 核对授权、遗漏清理和调度 |

只想查一条定理时，直接导入对应文件即可。模块路径表示证明依赖，声明仍按语义对象命名。例如 `SHITalgebra.E` 在 Core 中定义，Derived 为它补充了 `SameAdmission`。两处均可用 `open SHITalgebra` 后的 `E` 访问。新增模块时可参考[各层的职责](#新定义放在哪里)。

## 从问题找到定义、定理和反例

下表的 Lean 名字省略了 `SHITalgebra.` 前缀。最后一列给出文件或搜索词。在 [Tests](../../Tests.lean) 列出的专题文件中搜索测试命名空间。

| 我想知道 | 先读定义 | 再看证明 | 用什么检验 |
| --- | --- | --- | --- |
| 表里没有数据，怎么证明读写安全？ | [Model](../../SHITalgebra/Core/Base/Model.lean) 的 `Heap.step`、`Table.step` | [Soundness](../../SHITalgebra/Core/Base/Soundness.lean) 的 `project`、`simulation`、`check_iff_runs` | `SHITalgebra.Tests` |
| 移交后旧名字为什么失效？ | [Owner](../../SHITalgebra/Core/Owner/Owner.lean) 的 `Owner.resolve`、`Owner.OwnOK` | 同文件的 `move_iff`、`old_name_rejected`、`relay_move` | `SHITalgebra.Owner.Tests`、[移交后读旧名](../../examples/invalid/moved.ac) |
| 哪些信息足以决定后续检查？ | [Observation](../../SHITalgebra/Derived/Owner/Observation.lean) 的 `Path` | 同文件的 `path_iff`、`env_iff`，仅限整槽所有者指令 | [ObservationTests](../../Tests/Observation.lean) |
| 谁允许借用块里的写入？ | [Core 的 Borrow](../../SHITalgebra/Core/Borrow/Borrow.lean) 的 `enter`、`authorize` | [Derived 的 Borrow](../../SHITalgebra/Derived/Algebra/Borrow.lean) 的 `block_action`、`block_prefix` | `BorrowTests`、[反向写入反例](../../SHITalgebra/Examples/BorrowInverse.lean) |
| 为什么分支能共用后段，循环却可能失败？ | [EDepFlow](../../SHITalgebra/Core/E/DepFlow.lean) 的 `join`、`Balanced`、`build` | [Join](../../SHITalgebra/Derived/Algebra/Join.lean) 的 `Joined.build`、`join_forward` | [loop_counterexample](../../SHITalgebra/Examples/Join.lean) |
| 分配器和子资源按什么顺序清理？ | [EDepPartial](../../SHITalgebra/Core/E/DepPartial.lean) 的 `Legal`、`schedule`、`finish` | [ReleaseOrder](../../SHITalgebra/Derived/Algebra/ReleaseOrder.lean) 的 `cleanup_iff`、`emitted` | [同槽不同父的反例](../../SHITalgebra/Examples/ParentInverse.lean) |
| 局部替换能否放回循环？ | [CheckEquivalence](../../SHITalgebra/Derived/Algebra/CheckEquivalence.lean) 的 `SameCheck` | 同文件的 `SameCheck.iff_at`、`SameCheck.loop` | [FactorTests](../../SHITalgebra/Examples/CheckEquivalence.lean) |
| 并发冲突、调度与授权各检查什么？ | [Parallel.allow](../../SHITalgebra/Core/E/DepParallel.lean)、[Shuffle](../../SHITalgebra/Core/Concurrency/Interleave.lean)、[Capability.within](../../SHITalgebra/Core/E/Capability.lean) | [ParallelAdmission](../../SHITalgebra/Derived/Algebra/ParallelAdmission.lean) 的 `footprint_iff`、`SameAdmission.iff_requirements` | [AdmissionTests](../../SHITalgebra/Examples/ParallelAdmission.lean)、[未等待即写入](../../examples/invalid/task-busy.ac) |
| 什么样的整槽直线块恰好通过检查？ | [SafeRun](../../SHITalgebra/Core/Owner/OwnerSoundness.lean)、[ClosedRun](../../SHITalgebra/Core/Owner/ReturnBalance.lean) | [Check](../../SHITalgebra/Core/E/Check.lean) 的 `E.core_iff`、`E.block_iff` | [BlockTests](../../Tests/Assembly.lean) |
| 成功退出时，谁保证没有活槽？ | [Check](../../SHITalgebra/Core/E/Check.lean) 的 `prepare`、`assemble`、`check` | `E.safe_prefix` 管有限前缀，`E.closed` 管完整退出 | [AssemblyTests](../../Tests/Assembly.lean) |
| 每条路径都安全时能否改写到 E？ | [PathComplete](../../SHITalgebra/Derived/Algebra/PathComplete.lean) 的 `Closed`、`direct_iff` | [DelayJoin](../../SHITalgebra/Derived/Algebra/DelayJoin.lean) 的 `certified`、[LoopBoundary](../../SHITalgebra/Derived/Algebra/LoopBoundary.lean) 的 `single_round` | [两种等价标准下的交换循环](../../SHITalgebra/Examples/PathComplete.lean) |
| 删除一项规则后会怎样？ | [Irredundance](../../SHITalgebra/Derived/Algebra/Irredundance.lean) 的 `Checks` | `sound_iff`、`SlotCheck.closed_iff` | [单项反例与空出口条件](reference/Checking.md#整槽检查中哪些条件可以省去) |
| 连续移交一个资源会查多少层？ | [CheckCost](../../SHITalgebra/Derived/Algebra/CheckCost.lean) 的 `History.lookup` | `tight_all`、`tight_accepted` | [计数口径与最坏输入](reference/Checking.md#名字查询的代价) |
| 如何加速长移交链？ | [Owner.Indexed](../../SHITalgebra/Core/Owner/Owner.lean) 的 `lower` | `lower_eq` | [短块与长块原生对照](../../bench/CheckNames.lean) |
| 哪些临时引用可以省略？ | [C11.Transfer](../../Accord/Optimization/C11Transfer.lean) 的 `selfStore` 和 `schedule` | `selfStore_eq`、`schedule_safe`、`schedule_eq`、`delta_eq` | [写回与移交对照](../../Tests/Checks/CheckTransfers.lean) |
| 数值快照能否逐位读回？ | [C11.Snapshot](../../Accord/Optimization/C11Snapshot.lean) 的 `pack` 和 `read` | `tag_roundtrip`、`halves`、`pack_iff`、`read_pack` | [串行与任务中的向量读写](../../Tests/Checks/CheckSnapshots.lean) |
| 缓冲区头部可以不暂存吗？ | [C11.BufferAccess](../../Accord/Optimization/C11BufferAccess.lean) 的 `fuse` | `fuse_iff`、`fuse_effects`、`fuse_eq` | [融合与回退](../../Tests/Checks/CheckBufferAccess.lean) |
| 向量循环能复用布局检查吗？ | [C11.LoopView](../../Accord/Optimization/C11LoopView.lean) 的 `certify`、[C11.DenseLayout](../../Accord/Optimization/C11DenseLayout.lean) 的 `prepare` | `certified_path`、`certified_lookup`、`lookup_eq`、`reuse_eq` | [反例](../../Tests/Checks/CheckLoopView.lean) |
| 哪些循环可以省掉逐次下标检查？ | [C11.LoopBound](../../Accord/Optimization/C11LoopBound.lean) 的 `refine?` 与 [C11.Bound](../../Accord/Optimization/C11Bound.lean) 的 `eligible` | `eligible_access`、`dispatch_eq`、`certified_dispatch` | [反例](../../Tests/Checks/CheckLoopBound.lean) |
| 何时可以在调用点新建复合结果槽？ | [C11.ResultSlot](../../Accord/Optimization/C11ResultSlot.lean) 的 `complete` 与 `layoutOK` | `exactly_once`、`output_eq` | [路径与回退反例](../../Tests/Checks/CheckLoopBound.lean) |
| 何时可以省去元素加法的逐次溢出检查？ | [C11.Growth](../../Accord/Optimization/C11Growth.lean) 的 `Budget` 与 [C11.LoopGrowth](../../Accord/Optimization/C11LoopGrowth.lean) 的 `certify` | `checked_eq`、`rounds_le`、`Budget.guard_eq` | [首个错误与反例](../../Tests/Checks/CheckLoopGrowth.lean) |
| 哪些整数检查可以省去？ | [区间](../../Accord/Optimization/C11Interval.lean)与[记录更新](../../Accord/Optimization/C11RecordRange.lean) | `bounds_sound`、`initial`、`advance` | [写入顺序](../../Tests/Checks/CheckRecordRange.lean) |
| 浮点运算何时可以少做检查？ | [FloatRange](../../Accord/Optimization/C11FloatRange.lean) 的 `Bound` 与 `Rounded` | `canonical_eq`、`checkedI64_eq` | [循环回退](../../Tests/Checks/CheckFloatLoop.lean) |
| 计数器加一何时不会溢出？ | [Counter](../../Accord/Optimization/C11Counter.lean) 的 `certify` | `guard_bounds`、`add_safe` | [计数器反例](../../Tests/Checks/CheckCounter.lean) |
| 直接使用有符号运算会改变错误吗？ | [C11.CheckedAdd](../../Accord/Optimization/C11CheckedAdd.lean) 和 [C11.SignedDiv](../../Accord/Optimization/C11SignedDiv.lean) | `decode_fits`、`builtin_eq`、`signed_eq` | [数值边界回归](../../Tests/Checks/CheckBufferAccess.lean) |
| 中断时已经做完哪些操作？ | [PrefixSafety](../../Accord/Proof/PrefixSafety.lean) 的 `Drive.Failure` | `Failure.unique`、`Acceptance.runSource_error_safe` | [分配失败](../../Tests/Interpreter.lean)和 [步数耗尽](../../Accord/Proof/PrefixSafety.lean) |
| 已解析的 L1 怎样接到 E？ | [L1UnifiedProgram](../../SHITalgebra/Derived/L1/L1UnifiedProgram.lean) 的 `Program.lower` | 同文件的 `Program.coverage`、`Program.closed` | [L1UnifiedProgramTests](../../Tests/L1Parallel.lean) |

### 先分清几个相近的入口

- [Program](../../SHITalgebra/Core/E/Program.lean) 的 `E.build` 接受整槽帧和程序，返回出口帧与计划。[DepFlow](../../SHITalgebra/Core/E/DepFlow.lean) 的 `E.Dep.Flow.build` 接受带分配依赖的状态，返回新的状态。[Check](../../SHITalgebra/Core/E/Check.lean) 的 `E.check` 再检查闭合片段的组装与宿主授权。
- [Accord.IR.Flow](../../Accord/IR/Flow.lean) 中的 `Accord.Projection.plan?` 是参考解释器的实际路径。检查源码覆盖时，从这个调用点追踪。独立模型中的 `Program.lower` 有自己的输入和前提。
- [Core 的 Join](../../SHITalgebra/Core/Control/Join.lean) 定义所有者帧操作。[Derived 的 Join](../../SHITalgebra/Derived/Algebra/Join.lean) 研究依赖汇合与公共后段。借用定义与代数推论则扩展同一命名空间 `SHITalgebra.Owner.Borrow`。遇到同名文件，先看完整模块名，再看文件里的 `namespace`。

### 如何查一个定理

例如要查并发片段替换，在仓库根目录完成 `lake build` 后，把下面的代码交给 `lake env lean --stdin`。第一行按文件路径导入模块，其余行按命名空间引用声明。

```lean
import SHITalgebra.Derived.Algebra.ParallelAdmission
open SHITalgebra

#check E.Dep.Flow.SameCheck.iff_at
#check E.Dep.Flow.Parallel.footprint_iff
#check E.SameAdmission.iff_requirements
#print axioms E.Dep.Flow.Parallel.instantiate_eq
```

[SHITalgebra.lean](../../SHITalgebra.lean) 汇总核心和推论。单独验证研究样例可用 `import SHITalgebra.Examples`。查看 [Action](../../SHITalgebra/Derived/Algebra/Action.lean) 可以找到 `State`、`Action` 和 `denote`。

## 按主题查模块

以下按主要用途归类。每个模块链接到源文件。各组是阅读入口，实际依赖以文件开头的 `import` 为准。

[底层状态](#底层状态和所有者) · [借用与控制流](#借用调用和控制流) · [存储与并发](#构造存储和并发) · [E](#e-的检查入口) · [L1](#l1-投影与独立实验) · [证明](#证明与抽象) · [解释器](#解释器) · [附加契约](#附加契约与分配器示例) · [测试](#测试与示例)

### 底层状态和所有者

| 主题 | 模块 |
| --- | --- |
| 槽位、别名、参考堆与检查表 | [Model](../../SHITalgebra/Core/Base/Model.lean) · [Soundness](../../SHITalgebra/Core/Base/Soundness.lean) · [Composition](../../SHITalgebra/Core/Base/Composition.lean) · [Revocation](../../SHITalgebra/Derived/Base/Revocation.lean) · [SlotCycle](../../SHITalgebra/Derived/Base/SlotCycle.lean) · [Untagged](../../SHITalgebra/Derived/Base/Untagged.lean) |
| 名字、所有权、置换与可观察性 | [Owner](../../SHITalgebra/Core/Owner/Owner.lean) · [OwnerSoundness](../../SHITalgebra/Core/Owner/OwnerSoundness.lean) · [Binding](../../SHITalgebra/Core/Owner/Binding.lean) · [NamePermutation](../../SHITalgebra/Derived/Owner/NamePermutation.lean) · [Observation](../../SHITalgebra/Derived/Owner/Observation.lean) |
| 归还、标量和串行契约 | [ReturnBalance](../../SHITalgebra/Core/Owner/ReturnBalance.lean) · [Scalar](../../SHITalgebra/Core/Owner/Scalar.lean) · [Preserves](../../SHITalgebra/Core/Owner/Preserves.lean) |

### 借用、调用和控制流

| 主题 | 模块 |
| --- | --- |
| 词法借用与访问权限 | [Borrow](../../SHITalgebra/Core/Borrow/Borrow.lean) · [BorrowModes](../../SHITalgebra/Derived/Borrow/BorrowModes.lean) · [ExclMove](../../SHITalgebra/Derived/Borrow/ExclMove.lean) · [NestedExcl](../../SHITalgebra/Derived/Borrow/NestedExcl.lean) · [MixedBorrow](../../SHITalgebra/Derived/Borrow/MixedBorrow.lean) · [LocalLoan](../../SHITalgebra/Core/Borrow/LocalLoan.lean) · [NamedLoan](../../SHITalgebra/Core/Borrow/NamedLoan.lean) · [SharedAlias](../../SHITalgebra/Derived/Borrow/SharedAlias.lean) · [SharedRows](../../SHITalgebra/Derived/Borrow/SharedRows.lean) · [SharedScope](../../SHITalgebra/Core/Borrow/SharedScope.lean) |
| 作用域、汇合与控制流出口 | [Scope](../../SHITalgebra/Core/Control/Scope.lean) · [Join](../../SHITalgebra/Core/Control/Join.lean) · [AliasExit](../../SHITalgebra/Derived/Control/AliasExit.lean) · [AliasMeet](../../SHITalgebra/Derived/Control/AliasMeet.lean) · [Loop](../../SHITalgebra/Core/Control/Loop.lean) · [Jump](../../SHITalgebra/Core/Control/Jump.lean) · [Return](../../SHITalgebra/Core/Control/Return.lean) · [Target](../../SHITalgebra/Core/Control/Target.lean) · [Nested](../../SHITalgebra/Core/Control/Nested.lean) · [Structured](../../SHITalgebra/Core/Control/Structured.lean) · [Scoped](../../SHITalgebra/Core/Control/Scoped.lean) · [Lexical](../../SHITalgebra/Core/Control/Lexical.lean) · [ScopeStack](../../SHITalgebra/Core/Control/ScopeStack.lean) · [ReturnExit](../../SHITalgebra/Core/Control/ReturnExit.lean) · [ScopeKeys](../../SHITalgebra/Derived/Control/ScopeKeys.lean) |
| 直接调用与摘要 | [Call](../../SHITalgebra/Core/Call/Call.lean) · [Summary](../../SHITalgebra/Core/Call/Summary.lean) · [Rename](../../SHITalgebra/Core/Call/Rename.lean) · [SharedCall](../../SHITalgebra/Core/Call/SharedCall.lean) · [MixedCall](../../SHITalgebra/Derived/Call/MixedCall.lean) |
| 递归和调用帧 | [Recursion](../../SHITalgebra/Derived/Call/Recursion.lean) · [RecursiveArg](../../SHITalgebra/Derived/Call/RecursiveArg.lean) · [RecursiveCall](../../SHITalgebra/Derived/Call/RecursiveCall.lean) · [FrameLife](../../SHITalgebra/Derived/Call/FrameLife.lean) |
| 栈上的调用、借用和跳转 | [StackCall](../../SHITalgebra/Core/Call/StackCall.lean) · [StackLoan](../../SHITalgebra/Core/Call/StackLoan.lean) · [StackChain](../../SHITalgebra/Core/Call/StackChain.lean) · [StackSeries](../../SHITalgebra/Core/Call/StackSeries.lean) · [StackExclusive](../../SHITalgebra/Core/Call/StackExclusive.lean) · [StackMixed](../../SHITalgebra/Core/Call/StackMixed.lean) · [StackRounds](../../SHITalgebra/Core/Call/StackRounds.lean) · [StackBackedge](../../SHITalgebra/Core/Call/StackBackedge.lean) · [StackWhile](../../SHITalgebra/Core/Call/StackWhile.lean) · [StackJump](../../SHITalgebra/Core/Call/StackJump.lean) · [StackReturn](../../SHITalgebra/Core/Call/StackReturn.lean) |
| 已检查动作的擦除实验 | [CallErase](../../SHITalgebra/Derived/Control/CallErase.lean) · [LoopErase](../../SHITalgebra/Derived/Control/LoopErase.lean) · [NestedErase](../../SHITalgebra/Derived/Control/NestedErase.lean) · [RecursiveErase](../../SHITalgebra/Derived/Control/RecursiveErase.lean) · [ScopeErase](../../SHITalgebra/Derived/Control/ScopeErase.lean) |

### 构造、存储和并发

| 主题 | 模块 |
| --- | --- |
| 构造、解构和替换 | [Construct](../../SHITalgebra/Derived/Data/Construct.lean) · [Adopt](../../SHITalgebra/Derived/Data/Adopt.lean) · [Aggregate](../../SHITalgebra/Core/Data/Aggregate.lean) · [Replacement](../../SHITalgebra/Derived/Data/Replacement.lean) · [ReplaceTree](../../SHITalgebra/Derived/Data/ReplaceTree.lean) · [Deferred](../../SHITalgebra/Derived/Data/Deferred.lean) |
| 结果、错误路径与清理 | [Dispatch](../../SHITalgebra/Derived/Data/Dispatch.lean) · [CommonExit](../../SHITalgebra/Derived/Data/CommonExit.lean) · [SameTag](../../SHITalgebra/Derived/Data/SameTag.lean) · [NestedResult](../../SHITalgebra/Derived/Data/NestedResult.lean) · [ResultExit](../../SHITalgebra/Derived/Data/ResultExit.lean) · [Retry](../../SHITalgebra/Derived/Data/Retry.lean) · [Fallback](../../SHITalgebra/Derived/Data/Fallback.lean) · [Unwind](../../SHITalgebra/Derived/Data/Unwind.lean) |
| 分配来源、容器与存储约束 | [Storage](../../SHITalgebra/Core/Storage/Storage.lean) · [Bundle](../../SHITalgebra/Core/Storage/Bundle.lean) · [Creation](../../SHITalgebra/Core/Storage/Creation.lean) · [Order](../../SHITalgebra/Core/Storage/Order.lean) · [ParentRows](../../SHITalgebra/Derived/Storage/ParentRows.lean) · [Provider](../../SHITalgebra/Core/Storage/Provider.lean) · [Independent](../../SHITalgebra/Core/Storage/Independent.lean) · [Pinned](../../SHITalgebra/Core/Storage/Pinned.lean) · [Protection](../../SHITalgebra/Core/Storage/Protection.lean) · [Impact](../../SHITalgebra/Core/Storage/Impact.lean) · [ExportDeps](../../SHITalgebra/Derived/Storage/ExportDeps.lean) · [Residue](../../SHITalgebra/Derived/Storage/Residue.lean) · [Handles](../../SHITalgebra/Core/Storage/Handles.lean) · [Dynamic](../../SHITalgebra/Core/Storage/Dynamic.lean) · [Sibling](../../SHITalgebra/Core/Storage/Sibling.lean) · [Resize](../../SHITalgebra/Core/Storage/Resize.lean) |
| 区域、区间与视图 | [Arena](../../SHITalgebra/Core/Storage/Arena.lean) · [ArenaLoop](../../SHITalgebra/Derived/Storage/ArenaLoop.lean) · [ArenaPartition](../../SHITalgebra/Core/Storage/ArenaPartition.lean) · [Partition](../../SHITalgebra/Core/Storage/Partition.lean) · [Split](../../SHITalgebra/Core/Storage/Split.lean) · [SplitPins](../../SHITalgebra/Core/Storage/SplitPins.lean) · [OwnedParts](../../SHITalgebra/Derived/Storage/OwnedParts.lean) · [LoanPins](../../SHITalgebra/Core/Storage/LoanPins.lean) · [LoanJoin](../../SHITalgebra/Core/Storage/LoanJoin.lean) · [SharedView](../../SHITalgebra/Core/Storage/SharedView.lean) · [ViewPins](../../SHITalgebra/Core/Storage/ViewPins.lean) · [ViewRows](../../SHITalgebra/Derived/Storage/ViewRows.lean) · [ViewLifetime](../../SHITalgebra/Core/Storage/ViewLifetime.lean) · [ResizeView](../../SHITalgebra/Core/Storage/ResizeView.lean) · [ReturnView](../../SHITalgebra/Derived/Storage/ReturnView.lean) · [Alternatives](../../SHITalgebra/Core/Storage/Alternatives.lean) · [ReadJoin](../../SHITalgebra/Core/Storage/ReadJoin.lean) · [WriteJoin](../../SHITalgebra/Core/Storage/WriteJoin.lean) |
| 交错、分叉和任务 | [SplitCommute](../../SHITalgebra/Core/Concurrency/SplitCommute.lean) · [Interleave](../../SHITalgebra/Core/Concurrency/Interleave.lean) · [Reactive](../../SHITalgebra/Core/Concurrency/Reactive.lean) · [ForkTree](../../SHITalgebra/Core/Concurrency/ForkTree.lean) · [ForkBatch](../../SHITalgebra/Derived/Concurrency/ForkBatch.lean) · [ForkExit](../../SHITalgebra/Derived/Concurrency/ForkExit.lean) · [TaskLoans](../../SHITalgebra/Derived/Concurrency/TaskLoans.lean) · [TaskRows](../../SHITalgebra/Derived/Concurrency/TaskRows.lean) · [TaskSend](../../SHITalgebra/Core/Concurrency/TaskSend.lean) · [TaskReceive](../../SHITalgebra/Core/Concurrency/TaskReceive.lean) |
| 消息和端点 | [TransferExit](../../SHITalgebra/Core/Concurrency/TransferExit.lean) · [Mailbox](../../SHITalgebra/Core/Concurrency/Mailbox.lean) · [ChannelScope](../../SHITalgebra/Core/Concurrency/ChannelScope.lean) · [ChannelMoves](../../SHITalgebra/Derived/Concurrency/ChannelMoves.lean) · [Senders](../../SHITalgebra/Core/Concurrency/Senders.lean) · [SenderSpawn](../../SHITalgebra/Core/Concurrency/SenderSpawn.lean) |

### E 的检查入口

| 主题 | 模块 |
| --- | --- |
| 顺序核心和整体组装 | [Program](../../SHITalgebra/Core/E/Program.lean) · [Check](../../SHITalgebra/Core/E/Check.lean) · [ECapability](../../SHITalgebra/Core/E/Capability.lean) |
| 依赖来源、汇合与结构化检查 | [EDep](../../SHITalgebra/Core/E/Dep.lean) · [EDepSource](../../SHITalgebra/Core/E/DepSource.lean) · [EDepJoin](../../SHITalgebra/Core/E/DepJoin.lean) · [EDepRenew](../../SHITalgebra/Core/E/DepRenew.lean) · [EDepFlow](../../SHITalgebra/Core/E/DepFlow.lean) · [EDepJump](../../SHITalgebra/Core/E/DepJump.lean) · [EDepBirth](../../SHITalgebra/Core/E/DepBirth.lean) · [EDepPartial](../../SHITalgebra/Core/E/DepPartial.lean) |
| 区间、并发和通道接入 | [EDepViews](../../SHITalgebra/Core/E/DepViews.lean) · [EDepParallel](../../SHITalgebra/Core/E/DepParallel.lean) · [EDepChannel](../../SHITalgebra/Core/E/DepChannel.lean) · [EChannelSchedule](../../SHITalgebra/Core/E/ChannelSchedule.lean) · [EChannelCleanup](../../SHITalgebra/Core/E/ChannelCleanup.lean) |

### L1 投影与独立实验

| 主题 | 模块 |
| --- | --- |
| 调用、控制流和结果 | [L1](../../SHITalgebra/Derived/L1/L1.lean) · [L1Callee](../../SHITalgebra/Derived/L1/L1Callee.lean) · [L1Calls](../../SHITalgebra/Derived/L1/L1Calls.lean) · [L1CallFlow](../../SHITalgebra/Derived/L1/L1CallFlow.lean) · [L1Control](../../SHITalgebra/Derived/L1/L1Control.lean) · [L1Direct](../../SHITalgebra/Derived/L1/L1Direct.lean) · [L1Loop](../../SHITalgebra/Derived/L1/L1Loop.lean) · [L1Result](../../SHITalgebra/Derived/L1/L1Result.lean) · [L1Unwind](../../SHITalgebra/Derived/L1/L1Unwind.lean) · [L1Resume](../../SHITalgebra/Derived/L1/L1Resume.lean) · [L1TakeLast](../../SHITalgebra/Derived/L1/L1TakeLast.lean) · [L1Forms](../../SHITalgebra/Derived/L1/L1Forms.lean) |
| 递归组 | [L1RecGroup](../../SHITalgebra/Derived/L1/L1RecGroup.lean) · [L1RecChange](../../SHITalgebra/Derived/L1/L1RecChange.lean) · [L1RecGrow](../../SHITalgebra/Derived/L1/L1RecGrow.lean) · [L1RecUse](../../SHITalgebra/Derived/L1/L1RecUse.lean) |
| 任务和并行 | [L1Spawn](../../SHITalgebra/Derived/L1/L1Spawn.lean) · [L1TaskScope](../../SHITalgebra/Derived/L1/L1TaskScope.lean) · [L1TaskContracts](../../SHITalgebra/Derived/L1/L1TaskContracts.lean) · [L1ParFlow](../../SHITalgebra/Derived/L1/L1ParFlow.lean) · [L1ParScope](../../SHITalgebra/Derived/L1/L1ParScope.lean) · [L1ParLoop](../../SHITalgebra/Derived/L1/L1ParLoop.lean) · [L1ParChannel](../../SHITalgebra/Derived/L1/L1ParChannel.lean) · [L1ParInterleave](../../SHITalgebra/Derived/L1/L1ParInterleave.lean) · [L1ParPipeline](../../SHITalgebra/Derived/L1/L1ParPipeline.lean) · [L1ParCancel](../../SHITalgebra/Derived/L1/L1ParCancel.lean) |
| 组装与闭合程序 | [L1Unified](../../SHITalgebra/Derived/L1/L1Unified.lean) · [L1UnifiedInputs](../../SHITalgebra/Derived/L1/L1UnifiedInputs.lean) · [L1UnifiedProgram](../../SHITalgebra/Derived/L1/L1UnifiedProgram.lean) · [L1UnifiedRoute](../../SHITalgebra/Derived/L1/L1UnifiedRoute.lean) · [L1UnifiedChange](../../SHITalgebra/Derived/L1/L1UnifiedChange.lean) · [L1UnifiedRec](../../SHITalgebra/Derived/L1/L1UnifiedRec.lean) · [L1UnifiedContainer](../../SHITalgebra/Derived/L1/L1UnifiedContainer.lean) · [L1UnifiedViews](../../SHITalgebra/Derived/L1/L1UnifiedViews.lean) · [L1UnifiedJoin](../../SHITalgebra/Derived/L1/L1UnifiedJoin.lean) · [L1UnifiedParallel](../../SHITalgebra/Derived/L1/L1UnifiedParallel.lean) · [L1UnifiedChannel](../../SHITalgebra/Derived/L1/L1UnifiedChannel.lean) |
| 元数据和静态分析 | [L1Metadata](../../SHITalgebra/Derived/L1/L1Metadata.lean) · [L1MetadataReplay](../../SHITalgebra/Derived/L1/L1MetadataReplay.lean) · [L1ElementFamilies](../../SHITalgebra/Derived/L1/L1ElementFamilies.lean) · [L1StaticProjection](../../SHITalgebra/Derived/L1/L1StaticProjection.lean) · [L1StaticAudit](../../SHITalgebra/Derived/L1/L1StaticAudit.lean) · [L1StaticEligibility](../../SHITalgebra/Derived/L1/L1StaticEligibility.lean) · [L1StaticRows](../../SHITalgebra/Derived/L1/L1StaticRows.lean) · [L1StaticJoin](../../SHITalgebra/Derived/L1/L1StaticJoin.lean) · [L1StaticBackedge](../../SHITalgebra/Derived/L1/L1StaticBackedge.lean) · [L1StaticWalk](../../SHITalgebra/Derived/L1/L1StaticWalk.lean) · [L1StaticSpan](../../SHITalgebra/Derived/L1/L1StaticSpan.lean) |
| 存储窗口实验 | [L1StaticWindow](../../SHITalgebra/Derived/L1/L1StaticWindow.lean) · [L1StaticWindowCycle](../../SHITalgebra/Derived/L1/L1StaticWindowCycle.lean) · [L1StaticWindowFlow](../../SHITalgebra/Derived/L1/L1StaticWindowFlow.lean) · [L1StaticWindowInputs](../../SHITalgebra/Derived/L1/L1StaticWindowInputs.lean) · [L1StaticWindowPair](../../SHITalgebra/Derived/L1/L1StaticWindowPair.lean) · [L1StaticWindowRows](../../SHITalgebra/Derived/L1/L1StaticWindowRows.lean) · [L1StaticWindowSchedule](../../SHITalgebra/Derived/L1/L1StaticWindowSchedule.lean) |

### 证明与抽象

这一组用 Mathlib 或既有检查器证明何时可以复用结论。`tryLoop`、`Nested` 和带槽反向构造保留为独立实验。各项前提见[所有权与世代](reference/Ownership.md)和[检查条件](reference/Checking.md)。

| 推论 | 模块 |
| --- | --- |
| 所有者变换、借用与退出 | [Identities](../../SHITalgebra/Derived/Algebra/Identities.lean) · [Borrow](../../SHITalgebra/Derived/Algebra/Borrow.lean) · [Shared](../../SHITalgebra/Derived/Algebra/Shared.lean) · [BorrowContract](../../SHITalgebra/Derived/Algebra/BorrowContract.lean) · [ScopeExit](../../SHITalgebra/Derived/Algebra/ScopeExit.lean) · [Inverse](../../SHITalgebra/Derived/Algebra/Inverse.lean) · [BorrowInverse](../../SHITalgebra/Derived/Algebra/BorrowInverse.lean) |
| 依赖、汇合与循环 | [Dependency](../../SHITalgebra/Derived/Algebra/Dependency.lean) · [Reuse](../../SHITalgebra/Derived/Algebra/Reuse.lean) · [Obligations](../../SHITalgebra/Derived/Algebra/Obligations.lean) · [Join](../../SHITalgebra/Derived/Algebra/Join.lean) · [Loop](../../SHITalgebra/Derived/Algebra/Loop.lean) · [Nested](../../SHITalgebra/Derived/Algebra/Nested.lean) · [Rebind](../../SHITalgebra/Derived/Algebra/Rebind.lean) · [ExtraLinks](../../SHITalgebra/Derived/Algebra/ExtraLinks.lean) · [ParentInverse](../../SHITalgebra/Derived/Algebra/ParentInverse.lean) |
| 路径、规则与成本 | [PathComplete](../../SHITalgebra/Derived/Algebra/PathComplete.lean) · [DelayJoin](../../SHITalgebra/Derived/Algebra/DelayJoin.lean) · [LoopBoundary](../../SHITalgebra/Derived/Algebra/LoopBoundary.lean) · [Irredundance](../../SHITalgebra/Derived/Algebra/Irredundance.lean) · [CheckCost](../../SHITalgebra/Derived/Algebra/CheckCost.lean) |
| 清理和组合判据 | [ReleaseOrder](../../SHITalgebra/Derived/Algebra/ReleaseOrder.lean) · [Coverage](../../SHITalgebra/Derived/Algebra/Coverage.lean) · [ReleaseAlgebra](../../SHITalgebra/Derived/Algebra/ReleaseAlgebra.lean) · [CheckEquivalence](../../SHITalgebra/Derived/Algebra/CheckEquivalence.lean) · [ParallelAdmission](../../SHITalgebra/Derived/Algebra/ParallelAdmission.lean) |

### 解释器

从 [Main](../../Main.lean) 和 [Interpreter](../../Accord/Interpreter.lean) 进入。可运行范围见[解释器说明](../language/README.md)。

| `Accord/` | 模块 |
| --- | --- |
| 解析、类型与展开 | [Integer](../../Accord/Frontend/Integer.lean) · [Parser](../../Accord/Frontend/Parser.lean) · [Modes](../../Accord/Frontend/Modes.lean) · [Syntax](../../Accord/Frontend/Syntax.lean) · [Expand](../../Accord/Frontend/Expand.lean) · [Generic](../../Accord/Frontend/Generic.lean) · [Demand](../../Accord/IR/Demand.lean) · [Stage](../../Accord/Frontend/Stage.lean) |
| 降级、计划与执行 | [Lower](../../Accord/IR/Lower.lean) · [CheckedState](../../Accord/IR/CheckedState.lean) · [Flow](../../Accord/IR/Flow.lean) · [Plan](../../Accord/IR/Plan.lean) · [Boundary](../../Accord/IR/Boundary.lean) · [Loans](../../Accord/IR/Loans.lean) · [Foreign](../../Accord/Frontend/Foreign.lean) · [Runtime](../../Accord/Interpreter/Runtime.lean) · [Api](../../Accord/Api.lean) |
| 逻辑验证 | [OrderProof](../../Accord/Proof/OrderProof.lean) · [Predicates](../../Accord/IR/Predicates.lean) · [Logic](../../Accord/IR/Logic.lean) |

### 附加契约与分配器示例

这些证明和测试随默认构建一起检查。具体前提和反例见[附加契约与分配器示例](reference/Contracts.md)。

| 适用条件 | 模块 | 回归 |
| --- | --- | --- |
| 需要归还原实例 | [SameReturn](../../SHITalgebra/Derived/Call/SameReturn.lean) | [SameReturnTests](../../Tests/SameReturn.lean) |
| 限制写入范围，区分同槽重建 | [WriteSet](../../SHITalgebra/Derived/Call/WriteSet.lean) · [ReturnIdentity](../../SHITalgebra/Derived/Call/ReturnIdentity.lean) | [WriteSetTests](../../Tests/WriteSet.lean) |
| 整批计算成功后才写入 | [MultiCall](../../SHITalgebra/Derived/Call/MultiCall.lean) | [MultiCallTests](../../Tests/MultiCall.lean) |
| 同根独占转借共用一个单元 | [Reborrow](../../SHITalgebra/Derived/Borrow/Reborrow.lean) | [ReborrowTests](../../Tests/Reborrow.lean) |
| 逐轮回收 Arena 的临时块 | [ArenaScope](../../SHITalgebra/Examples/ArenaScope.lean) | [ArenaScopeTests](../../Tests/ArenaScope.lean) |

### 测试与示例

研究用例按主题拆出。可执行断言和构造反例会随 `lake build` 检查。

[Action](../../SHITalgebra/Examples/Action.lean) · [ArenaScope](../../SHITalgebra/Examples/ArenaScope.lean) · [Borrow](../../SHITalgebra/Examples/Borrow.lean) · [BorrowContract](../../SHITalgebra/Examples/BorrowContract.lean) · [BorrowInverse](../../SHITalgebra/Examples/BorrowInverse.lean) · [CheckEquivalence](../../SHITalgebra/Examples/CheckEquivalence.lean) · [Dependency](../../SHITalgebra/Examples/Dependency.lean) · [Inverse](../../SHITalgebra/Examples/Inverse.lean) · [Join](../../SHITalgebra/Examples/Join.lean) · [Loop](../../SHITalgebra/Examples/Loop.lean) · [Nested](../../SHITalgebra/Examples/Nested.lean) · [ParallelAdmission](../../SHITalgebra/Examples/ParallelAdmission.lean) · [ParentInverse](../../SHITalgebra/Examples/ParentInverse.lean) · [PathComplete](../../SHITalgebra/Examples/PathComplete.lean) · [ReleaseAlgebra](../../SHITalgebra/Examples/ReleaseAlgebra.lean) · [Reuse](../../SHITalgebra/Examples/Reuse.lean) · [ScopeExit](../../SHITalgebra/Examples/ScopeExit.lean) · [Shared](../../SHITalgebra/Examples/Shared.lean)

回归测试保留 `import Tests` 入口，也可以单独导入[上表](#附加契约与分配器示例)的回归模块或下列模块。

[Assembly](../../Tests/Assembly.lean) · [Borrow](../../Tests/Borrow.lean) · [Calls](../../Tests/Calls.lean) · [Capability](../../Tests/Capability.lean) · [Concurrency](../../Tests/Concurrency.lean) · [Control](../../Tests/Control.lean) · [Creation](../../Tests/Creation.lean) · [L1](../../Tests/L1.lean) · [L1Parallel](../../Tests/L1Parallel.lean) · [L1Static](../../Tests/L1Static.lean) · [L1Unified](../../Tests/L1Unified.lean) · [Observation](../../Tests/Observation.lean) · [Owner](../../Tests/Owner.lean) · [Program](../../Tests/Program.lean) · [Replacement](../../Tests/Replacement.lean) · [Results](../../Tests/Results.lean) · [Stack](../../Tests/Stack.lean) · [Storage](../../Tests/Storage.lean) · [Views](../../Tests/Views.lean)

- [模型测试](../../Tests.lean) 和 [解释器测试](../../Tests/Interpreter.lean) 分别检查 Lean 模型与源码行为。搜索 `#guard` 可定位可执行断言。
- [分支授权定理](../../SHITalgebra/Derived/Algebra/Capability.lean) 引用[集合覆盖引理](../../SHITalgebra/Derived/Algebra/KeySet.lean)。[SICP 示例](../../examples/Sicp.lean) 展示解释器调用。

[检查器基准](../../bench/Check.lean)按输入规模测量时间和分配。[名字查询基准](../../bench/CheckNames.lean)对比两种移交检查实现。复现步骤见[单仓基准](../../bench/README.md#单仓基准)。[批量复核脚本](reference/Replay.lean)从测试库读取已有定义。[运行方式与预期结果](reference/Verification.md)单独列出。

## 新定义放在哪里

1. 跟着语义对象放。引入一个操作时，把状态、拒绝条件和单步规则放在一起。单步引理跟随操作，构造反例放入同主题的 Examples 文件，固定回归放入 Tests。
2. 第二个使用方出现时，再提取公共定理。让两个使用方都能导入它，保留能区分前提差异的测试。可参考 [Owner.relay_move](../../SHITalgebra/Core/Owner/Owner.lean) 与[队列交接](../../SHITalgebra/Derived/Control/ScopeKeys.lean)。
3. 跨模块的等价、组合和可逆性证明放在 `SHITalgebra/Derived/Algebra/`。如果一个新结论要改变执行或诊断，另到 `Accord/` 核对实际使用点。
4. 新增、移动或改名模块时，更新本页对应的主题行，并在[参考文档](README.md#按问题查证明)说明证明前提、适用范围和反例。
