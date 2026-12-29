# 并行循环、交错与流水线

[Lean 工程](../README.md) · [查定理](../Guide.md) · [复核记录](Verification.md)

## 并行臂内的循环

[`L1.ParLoop`](../../../SHITalgebra/Derived/L1/L1ParLoop.lean) 复用两臂的参数、创建前缀、返回布局和父任务后段。每臂可以组合有限语句块、分支、顺序和嵌套 `while`。`lower` 无需输入迭代次数或调度。

1. `summarized` 证明每条有限源路径都有一份覆盖其访问且返回结果相同的摘要。循环头包含条件读和所有能回到循环头的路径上的读写。即使循环执行零轮，也会读条件，并且要检查后续是否返回。循环内的提前返回会跳过本臂的剩余语句。
2. `independent` 在合并事件前检查两臂的访问权限。同一名字只能跨臂共享读。每条获准的读写都保持所有权表不变，因此可以用已有的 E 分支选择单次访问，用 E 循环表示重复。`checked` 证明整份计划通过资源和能力检查。
3. `coverage` 证明同一份计划覆盖两臂各自任意有限轮数和保留臂内次序的任意交错。实际回放保留重复的访问、条件读取和结果移交，父任务正常退出后按世代结清。

**验证边界。** E 循环保守地允许重复选择摘要里的访问。只有同时满足源执行关系 `Runs` 和交错条件 `Shuffle` 的序列才用于解释实际执行，不能从 E 计划反推源程序的执行顺序。摘要仍按分支和返回组合展开，规模可能随分支数增长。这里限制并行区内只读写已有整槽，尚未接入迭代中的创建和释放、显式 `break` 与 `continue`、通道或底层线程同步，也不证明终止。

在仓库根目录执行 `lake build` 后，用 PowerShell 复现 [L1ParLoopTests](../../../Tests/L1Parallel.lean)。

```powershell
@'
import Tests
open SHITalgebra L1ParLoopTests
#eval noneRan
#eval different
#eval returned
#eval checks
#print axioms L1.ParLoop.summarized
#print axioms L1.ParLoop.independent
#print axioms L1.ParLoop.checked
#print axioms L1.ParLoop.coverage
'@ | lake env lean --stdin
```

| 回放 | 并行访问次数 | 父任务收到的值 | 清理顺序 |
| --- | ---: | --- | --- |
| 两臂零轮 | 2 | (2, 3) | 8、7、1 |
| 左两轮，右一轮 | 8 | (81, 62) | 8、7、1 |
| 左臂第二轮提前交回 4，右臂继续 | 8 | (44, 62) | 2、7、8、1 |

`checks` 前两项接受嵌套循环和不可达的越权后缀。后五项分别拒绝零轮时漏返回、读取另一臂的私有条件、写共享输入、回边分支越权写、交回另一臂的资源。

## 并行循环的局部资源与清理

[`L1.ParScope`](../../../SHITalgebra/Derived/L1/L1ParScope.lean) 单独验证两臂各有一个 `while` 的情形。每次判断先读条件。条件为假时直接交回约定的结果，不创建临时量。条件为真时执行本轮的 `root` 和 `alloc` 前缀，再执行带分支和提前返回的有限读写。左、右臂可以各自运行任意有限轮。

1. `close` 复用 `scan` 和 `Resume.restore`。回到循环头和提前返回都先清理局部作用域。返回值只能取自本臂跨轮持有的资源。
2. `each_round` 和 `reclaimed` 把清理落实到每轮的实际堆。名字和分配依赖回到入口状态，临时槽被清空且世代加一，清理保留外层资源在本轮写入的内容。
3. `independent` 验证两臂对常驻资源的访问没有读写冲突，临时槽位互不重叠。外层分配器须交给申请资源的那一臂。分配器名字在投影为 `create` 后消失，检查在投影前完成。
4. `checked` 和 `coverage` 证明整份计划通过 E 检查，保留各臂顺序的轮次交错可在该计划中回放，父任务最终按世代结清。

此处以一轮完整作用域为交错单位，一份计划可以回放不同的轮次调度。下一节允许两臂的局部作用域同时存活。

在仓库根目录执行 `lake build` 后，用 PowerShell 复现 [L1ParScopeTests](../../../Tests/L1Parallel.lean)。前三行依次显示父任务读到的左右值、释放名字和临时槽 40、50、60 的最终世代。

```powershell
@'
import Tests
open SHITalgebra L1ParScopeTests
#eval zero
#eval repeatBoth
#eval early
#eval checks
#eval [true,false].map fun flag => (L1.ParScope.lower [] L1.Unified.discard (via flag)).isSome
#print axioms L1.ParScope.reclaimed
#print axioms L1.ParScope.each_round
#print axioms L1.ParScope.independent
#print axioms L1.ParScope.checked
#print axioms L1.ParScope.coverage
'@ | lake env lean --stdin
```

| 回放 | 交回的值 | 释放顺序 | 临时槽世代 |
| --- | --- | --- | --- |
| 两臂零轮 | (2, 3) | 9、8、7、1 | (0, 0, 0) |
| 左两轮，右一轮 | (81, 62) | 5、4、6、5、4、9、8、7、1 | (2, 2, 1) |
| 左臂第二轮提前返回 9 | (44, 62) | 5、4、6、5、4、2、7、8、1 | (2, 2, 1) |

左臂每次都先释放子资源 5，再释放分配器 4。`checks` 只有首项通过，其余覆盖临时量逃逸、局部量用作入口条件、槽位冲突、非法分配器和越权写入。最后一组 `via` 仅在分配器交给左臂时通过。

## 并行循环的逐指令交错

[`L1.ParInterleave`](../../../SHITalgebra/Derived/L1/L1ParInterleave.lean) 沿用上一节的两臂程序。每次调度选择一条资源指令，包括条件读取、创建、读写和编译器插入的每一条释放。两臂可以同时持有临时资源，一臂也可以在另一臂尚未清理时开始下一轮。

1. `check` 先运行 `ParScope.lower`，再收集两臂各自一轮内各条路径的访问，包含自动清理。跨臂的两条指令要么都只读，要么已解析的名字和槽位都不同。检查无需知道循环次数或枚举调度。
2. `serial` 证明独立指令交错后的名字绑定与资源表等同于先左后右执行的结果。实际堆按调度顺序读取，证明不要求读取记录相同。
3. `expanded` 和 `all_orders` 覆盖任意两条有限的 `Runs` 路径。调度中 `true` 取左臂，`false` 取右臂，必须按各臂原有顺序恰好取完。通过静态检查后，`lower` 对每个合法调度生成相应的 E 计划。
4. `checked`、`safe_prefix` 和 `coverage` 分别验证计划通过 E 检查、每个执行前缀保持 `OwnOK` 与 `NoFuture`，以及交错后结果移交、父任务后续路径和最终清理。

交错范围限于两臂的循环。入口准备和结果移交仍按原计划执行。临时量不能逃逸。下一节在这个模型上增加单槽通信。

在仓库根目录执行 `lake build` 后，用 PowerShell 复现 [L1ParInterleaveTests](../../../Tests/L1Parallel.lean)。

```powershell
@'
import Tests
open SHITalgebra L1ParInterleaveTests
#eval snapshots
#eval report mixed
#eval report (takeLeft 17 ++ takeRight 6)
#eval zero
#eval checks
#print axioms L1.ParInterleave.serial
#print axioms L1.ParInterleave.expanded
#print axioms L1.ParInterleave.all_orders
#print axioms L1.ParInterleave.checked
#print axioms L1.ParInterleave.safe_prefix
#print axioms L1.ParInterleave.coverage
'@ | lake env lean --stdin
```

`snapshots` 从计划中取出指令，用 `Owner.run` 回放到指定位置。下表的步数从两臂准备完成后开始计算。

| 步数 | 左臂分配器槽 40 | 左臂槽 50 的值与世代 | 右臂槽 60 的值与世代 |
| --- | --- | --- | --- |
| 5 | 0 | 1，0 | 6，0 |
| 11 | 空 | 空，1 | 6，0 |
| 14 | 0 | 1，1 | 6，0 |
| 19 | 0 | 7，1 | 空，1 |

两次 `report` 都交回 44 和 62，槽 40、50、60 的最终世代为 2、2、1。交错时临时资源按 5、4、6、5、4 释放，先左后右时按 5、4、5、4、6 释放。两臂零轮时只清理外层资源。

`checks` 输出 `(true, true, false, false, false, false)`。共享读通过。两臂临时量同名但槽位不同，整轮调度通过，逐指令检查拒绝。最后三项拒绝缺步、多步和总步数正确但左臂已耗尽的调度。

## 并行循环内的单槽通信

[`L1.ParChannel`](../../../SHITalgebra/Derived/L1/L1ParChannel.lean) 在上述两臂之间使用一个单槽通道。每个执行循环体的轮次交接一条消息。左臂选择本轮创建的普通资源作为载荷，右臂以自己一个局部值的自动清理位置作为接收点。这里用清理位置表示同步点，尚未决定源码语法。

以 [L1ParChannelTests](../../../Tests/L1Parallel.lean) 的第一轮为例，左臂原本要释放载荷 5，再释放分配器 4。右臂原本要释放临时值 6。现在两臂按下列顺序完成交接。

1. 左臂把 5 移给队列 20，暂停到接收完成。此时分配器 4 仍然存活。
2. 右臂可以继续创建和访问自己的临时值 6。到达接收点后，把 20 移给 30，读 30 并自动释放 30，再释放 6。
3. 左臂继续清理 4。下一轮可以复用载荷的槽位，世代已推进。

`bits` 把通信调度投影回普通交错，保留右臂在等待期间的工作。接收对应原有左右两条清理指令。`render` 用实际交接替换这两个清理点，拒绝跳过交接、队列占用期间重发、发送者提前继续和未配对的退出。

- `mailbox` 核对开放、无借用条件下两次移动与 `Mailbox.offer/take` 的名字变换一致。`simulate` 证明等待期间普通指令保持队列持有的绑定，实际接收和清理得到原调度的出口资源表。
- `paired` 证明完整调度中的发送、接收以及原交错中两个指定名字的释放次数相等。`balanced` 将资源表结论接入 `ParInterleave.lowerWith`，复用 E 检查、任意执行前缀的安全性、结果交回和父任务清理。
- 本节验证给定的有限调度。接收、读、释放和右臂同步点的清理组成一个调度步骤，步骤内部仍逐条检查资源安全。未覆盖发方不等待的流水线、断连和取消、任意接收处理函数、死锁或平台同步。断连和取消在[原有通道模型](Parallel.md#统一顺序入口的通道交接)中单独验证。

在仓库根目录执行 `lake build` 后，用 PowerShell 复现。

```powershell
@'
import Tests
open SHITalgebra L1ParChannelTests
#eval snapshots
#eval report both
#eval zero
#eval checks
#print axioms L1.ParChannel.mailbox
#print axioms L1.ParChannel.paired
#print axioms L1.ParChannel.simulate
#print axioms L1.ParChannel.balanced
#print axioms L1.ParChannel.checked
#print axioms L1.ParChannel.safe_prefix
#print axioms L1.ParChannel.coverage
'@ | lake env lean --stdin
```

`snapshots` 从 E 计划回放，依次显示 5、20、30 的绑定、槽 50 的内容与世代、最近读数。第二轮接收后读数从 6 变为 7，释放后槽 50 为空且世代为 2。`report both` 显示两轮都按 5 → 20 → 30 移交，按 30、6、4 清理。左臂第二轮提前返回，父任务读到 44 和 62。`zero` 给出两臂都不进入循环体时的世代 (0, 0)。

`checks` 两组都只有首项通过。第一组的漏发、重复发送、发送方提前继续、跳过交接与正常调度具有相同的普通交错投影，另外两项检查截断和多余接收。第二组检查队列名与外层名字冲突、接收名与局部量或队列冲突、发送分配器和错误的接收位置。

## 单槽通道中的流水线

[`L1.ParPipeline`](../../../SHITalgebra/Derived/L1/L1ParPipeline.lean) 允许发送成功后立即进入下一轮。**队列仍只放一条消息**。生产者准备下一条时，两条消息同时存活，需要两个不同的载荷槽。实验使用两个预留槽轮换，不增加 E 指令。

| 时刻 | 生产者名 5 | 队列名 20 | 接收名 30 |
| --- | --- | --- | --- |
| 第一条已发出 | 空 | 槽 50，值 6 | 空 |
| 第二条已准备 | 槽 51，值 7 | 槽 50，值 6 | 空 |
| 接收第一条 | 槽 51，值 7 | 空 | 槽 50，值 6 |
| 第一条已清理 | 槽 51，值 7 | 空 | 空 |
| 重试成功 | 空 | 槽 51，值 7 | 空 |

两臂仍以本轮指定局部值的清理点表示交接。发送消耗左臂的清理点，把载荷移给队列并切换生产者槽。接收消耗右臂的清理点，读完后只释放队列交出的那一代载荷。接收、读取、清理仍是一个调度步骤。

- `allowed` 检查载荷为独立值，或由循环入口已存活且左臂可用的分配器提供。上一节的局部分配器 4 在第一轮结束时就会释放，这里把它提到循环外。备用槽必须空闲，且不能与任一臂的局部槽重叠。
- `full` 证明满队列拒发时两个所有者都保留。`waiting` 证明等待期间任意一段合法的普通工作都保留队列中消息的内容和世代。`delivered` 证明接收读出该值，旧槽世代推进一次，生产者槽的内容和世代不变。
- `simulate` 按调度归纳，关联原来只用一个载荷槽的资源表与实际双槽表。`balanced` 从整槽上下文取得空引用表的事实，证明完整调度恢复原出口表。`paired`、`checked`、`safe_prefix` 和 `coverage` 覆盖交接次数、E 检查、执行前缀与父任务收尾。

本节只检查给定的有限调度。调度记录成功的交接。满队列时调用 `Mailbox.tryOffer` 可以失败后重试，直接把失败记作成功发送会被拒绝。接收端取消、遗留消息的关闭清理、多生产者、真实线程同步和活性不在本节范围内。

在仓库根目录执行 `lake build` 后，用 PowerShell 复现 [L1ParPipelineTests](../../../Tests/L1Parallel.lean)。

```powershell
@'
import Tests
open SHITalgebra L1ParPipelineTests
#eval snapshots
#eval retry
#eval report (plan overlap)
#eval rotated
#eval zero
#eval checks
#eval localAlloc
#print axioms L1.ParPipeline.full
#print axioms L1.ParPipeline.waiting
#print axioms L1.ParPipeline.delivered
#print axioms L1.ParPipeline.simulate
#print axioms L1.ParPipeline.paired
#print axioms L1.ParPipeline.balanced
#print axioms L1.ParPipeline.checked
#print axioms L1.ParPipeline.safe_prefix
#print axioms L1.ParPipeline.coverage
'@ | lake env lean --stdin
```

`snapshots` 依次显示名字 5、20、30 的绑定、槽 50 和 51 的内容、最近读数。`retry` 从回放前缀尝试发送，再从拒发返回的状态继续执行接收方指令并重试。两次发送结果为 `false` 和 `true`。两轮和三轮回放都交回 44、62。三轮的创建槽依次为 50、51、50，最终两槽世代为 2、1。零轮不创建载荷。

`checks` 两组都只有首项通过。第一组拒绝满队列再次成功发送、绕过发送、空队列接收和截断调度。第二组拒绝备用槽与原槽、常驻分配器、右臂局部量或外层输入重叠。`localAlloc` 为 `(true, false)`，同一条普通交错可通过原检查，但让消息跨越本轮分配器的寿命会被流水线检查拒绝。

## 流水线接收方提前退出

[`L1.ParCancel`](../../../SHITalgebra/Derived/L1/L1ParCancel.lean) 沿用单槽通道和两个轮换的载荷槽。接收方结束时，已入队的消息与还没发出的值可以同时存活。各自当前的所有者决定由谁清理。

| 退出时的情况 | 清理责任 | 循环中生成的指令 |
| --- | --- | --- |
| 退出前已经接收 | 接收方在接收步骤内读完并清理 | `free 30` |
| 已入队，直到退出仍未接收 | 父任务等两臂结束后清理，不读取载荷 | `free 20` |
| 断连后发送失败 | 生产者在原来的本轮清理点释放 | `free 5` |

实验用 `Schedule.before` 表示正常交错。接下来的一条指令是右臂最后一步，可以是退出条件读取，也可以是提前返回时的局部清理。此后 `Schedule.after` 只能记录生产者的工作和拒发。`weave` 要求右臂已走完，左臂也不能漏掉剩余操作。每次拒发都必须对应原来载荷的清理点。两个任务的循环操作全部结束后，只有队列仍占用时才生成 `free 20`，随后才移交返回结果、清理常驻分配器。

- `ParPipeline.renderWith` 和 `simulateWith` 让正常排空和提前退出共用开放阶段的指令生成与证明。`finish_ok` 证明断连后的工作和队列清理能恢复循环出口资源表。
- `discard` 验证剩余局部操作保留队列载荷的内容和世代。它对照 `Mailbox.destroy` 验证汇合时生成的释放指令，释放后世代加一，最近读数不变，再次销毁失败。
- `cleanup_counts` 和 `accounted` 对实际生成的循环指令计数。成功发送次数等于接收次数加上队列释放次数，队列最多释放一次。原有载荷的清理次数等于生产者、队列和接收者三处释放次数之和。`coverage` 将这些结论与结果移交和父任务清理组合起来。

本节只覆盖给定的有限调度，断连发生在接收方完成本臂路径时。接收、读取和释放仍是同一个调度步骤。尚未覆盖处理中途异步取消、拒发后把值改交其他任务、多生产者竞争或平台同步。

在仓库根目录执行 `lake build` 后，用 PowerShell 复现 [L1ParCancelTests](../../../Tests/L1Parallel.lean)。

```powershell
@'
import Tests
open SHITalgebra L1ParCancelTests
open L1ParPipelineTests (report)
#eval snapshots
#eval destroy
#eval report (plan pending)
#eval report (plan first)
#eval report mixed
#eval report drained
#eval report returned
#eval checks
#print axioms L1.ParPipeline.simulateWith
#print axioms L1.ParPipeline.split_exit
#print axioms L1.ParCancel.finish_ok
#print axioms L1.ParCancel.discard
#print axioms L1.ParCancel.cleanup_counts
#print axioms L1.ParCancel.accounted
#print axioms L1.ParCancel.balanced
#print axioms L1.ParCancel.checked
#print axioms L1.ParCancel.safe_prefix
#print axioms L1.ParCancel.coverage
'@ | lake env lean --stdin
```

`snapshots` 依次显示名字 5、20、30 的绑定，槽 50、51 的值与世代，以及最近读数。`destroy` 的六项均为真，核对销毁、重复销毁被拒和计划回放结果。

| 回放 | 情形 | 释放顺序 |
| --- | --- | --- |
| `pending` | 旧消息在队列，新消息待发 | 5、20、4、2、7、8、1 |
| `first` | 首次发送前就退出 | 5、5、4、2、7、8、1 |
| `mixed` | 第一条已接收，第二条遗留，第三条拒发 | 30、6、5、20、4、2、7、8、1 |
| `drained` | 已收到第一条，第二条拒发 | 30、6、5、4、2、7、8、1 |
| `returned` | 右臂提前返回并先清理自己的局部量 | 6、5、20、4、2、7、8、1 |

`checks` 只有前两项通过。其余依次拒绝跳过拒发、伪造拒发、少一步、多一步、满队列再次成功发送、右臂未走完。最后一项验证原有正常排空模式也不接受把拒发记成成功发送。
