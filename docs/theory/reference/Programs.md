# 闭合程序与任务汇合

[Lean 工程](../README.md) · [查定理](../Guide.md) · [复核记录](Verification.md)

## 新 L1 的闭合程序入口

[L1UnifiedProgram.lean](../../../SHITalgebra/Derived/L1/L1UnifiedProgram.lean) 的 `L1.Unified.Program.lower parent child handlers src` 接受已解析的程序、父子两侧的授权和结果处理器，返回 `Option Output`。用 `out.piece` 取得 E 资源投影。实际执行还要保留任务树里的启动结果、等待位置和各并发片段原有的调度信息。

| 程序节点 | 接受的输入 | 组合条件 |
| --- | --- | --- |
| `part` | 普通或附带实例清单的 `Body`、并行分支、臂内循环、整轮交错、逐指令交错、单槽交接、流水线、接收方提前退出 | 各自沿用原来的降级条件。指定交错时，`Rounds` 携带两臂的源路径证明 |
| `seq` | 两个闭合程序 | 前段从空表回到空表，后段可以复用槽位 |
| `tasks` | 任务作用域和 Ok、Err 两个闭合后段 | 两个后段都须通过检查。先结清作用域，运行时只接选中的后段 |

`Fragment.checked` 复用各入口的证明。`Linked.good` 由各片段的入口、出口和授权合成整份计划。`Program.checked` 对照 `E.Capability.check`，`Program.accepts_core` 核对 E 对整槽片段的判定。`Program.coverage` 对各叶子已有的回放和所选任务路径证明等待配平、能力授权、每个前缀的资源安全与完整退出后的逐槽逐世代配平。

### 实例布局与清理授权

[Metadata](../../../SHITalgebra/Derived/L1/L1Metadata.lean) 在 `Program.lower` 的 `.part (.managed defs body)` 入口检查已经展开的顺序程序。先让 `Unified.lower` 核对所有权、分配器依赖、权限和退出顺序，再将整槽代码与字节窗口按相同控制结构配对，最后让 E 核准加入请求后的计划。

- 每个实际出现的 `C` 按内部创建名与槽号在 `defs` 中唯一命中。声明可给出块的基址、长度、底层实例号和一个清理能力。已知块须与其余活块分离。两个创建点若需要不同契约且复用同一槽，应分配不同的内部创建名。
- `R/W` 不改表。`inherit_move` 证明移交只换名字。`free_iff` 确认清理取当前实例的契约，有需要就在该条 `F` 前发出请求，随后删行。复用同一槽会重新查声明。已有词法 `onDrop` 仍独立执行，同一义务只应提供一次。
- 窗口带有从创建历史取得的全部活槽清单。`observed` 与 `pin_fixed` 逐行核对当前块，包含这次没有访问的邻居。未指定布局的行在首次窗口固定。普通 `.body` 片段也经过跨窗口检查，保留原回放计划。直接调用较低层的 `Unified.lower` 仍只检查窗口内部。
- 分支按整张表取并集。`across_sound` 保证每个输入候选都通过同一步。共用清理点要求请求一致，独立出口可各自请求不同能力。循环保留零轮，必要时将第一轮出口并入入口重验一次。仍不闭合就拒绝。这个上限限制静态推导，允许运行时重复任意有限轮。

`Program.managed` 由同一次成功降级得到 E 的核准计划，以及每条有限 `Metadata.Path` 从空表出发、按父环境授权清理并回到空表的证明。原计划到新计划的回放与任务授权见[并发片段与清理契约](#并发片段与清理契约)。

### 动态容器的元素清理契约

在 `Program.lower` 中使用 `.part (.dynamic defs families body)`。普通创建仍按 `defs` 核对。只有 `container` 和 `takeLast` 生成的块携带容器来源标记，块内的创建按 `Family` 取得清理能力。标记不增加 E 指令。相同的内部容器名和槽基址共用一份元素契约，需要不同契约的创建点应使用不同的内部标识。元素布局仍按实例在第一次窗口固定。

- [静态摘要](../../../SHITalgebra/Derived/L1/L1ElementFamilies.lean) 按源码收集两臂、循环体和被调者中的容器位置。每个用到的位置都要唯一匹配，`release := none` 显式表示无需请求。父环境必须允许去重后的全部清理键。即使输入为空，也不能借子环境的权限通过检查。
- `requirements_static` 证明擦除输入不改变元素授权摘要。`register_element` 证明同一位置的任意新名字、新槽和初值都登记同一份已获授权的契约。普通创建即使复用相同名字与槽也不能匹配这份契约。
- `session_balance` 证明对任意长度及通过检查的 `push / pop / putBack` 组合，元素创建数等于局部清理数。`take_balance` 证明成功取末元时恰好交出一个元素。移交保留契约，实际请求只在释放发生时插入。
- `Program.dynamic` 给出 E 核准、静态元素授权与所有有限完整路径的实例表配平。`dynamic_route` 连接源路径和带请求的程序回放。实际回放仍按输入生成。哪些片段可以独立于输入判定，见[动态片段的静态判定](#动态片段的静态判定)。

在仓库根目录运行 `lake build` 后可复现 [L1FamilyTests](../../../Tests/L1Static.lean)。`vec` 和 `take` 返回请求序列、释放名和最后读数。父环境的键 11 在统一计划中编码为 22。

```powershell
@'
import Tests
open SHITalgebra L1FamilyTests
#eval [0,1,2,3].map fun n => (n, vec n, accepts n [7])
#eval take (.last [1,2] 77)
#print axioms L1.Metadata.requirements_static
#print axioms L1.Metadata.session_balance
#print axioms L1.Metadata.take_balance
#print axioms L1.Unified.Program.dynamic
#print axioms L1.Metadata.dynamic_route
'@ | lake env lean --stdin
```

### 动态片段的静态判定

[`Metadata.Static.decideProgram`](../../../SHITalgebra/Derived/L1/L1StaticProjection.lean) 对 `.dynamic` 片段使用空容器和规范的读写交错。取末元仍核对成功、失败两条出口。其他片段保留原输入，包含逐槽声明的 `.managed`。顺序组合和任务的两条后段递归使用同一判定，任务本身仍按原脚本核查。

| 结果 | 含义 |
| --- | --- |
| `some true` | 原程序与投影程序的 `Program.lower` 都会成功 |
| `some false` | 两者都会失败，例如缺少父环境的元素清理权限 |
| `none` | 静态判定没有结论，`Static.accepts` 退回原程序检查 |

`exact_result` 证明前两行。`accepts_iff` 证明包含回退的判定与具体降级成功等价。`accepts_e` 进一步给出原始输入的 E 核准计划。静态判定不生成实际释放序列，不能用空样本的计划执行非空程序。

1. [`input_shape`](../../../SHITalgebra/Derived/L1/L1UnifiedInputs.lean) 在每个出口保留代码间的对应关系，区分容器块、并行读写段和固定片段。
2. [`Fits`](../../../SHITalgebra/Derived/L1/L1StaticRows.lean) 让实例表与 E 的活名字、槽位和清理授权对齐。新建、移交、读写和释放都保持对应，E 的空出口只能对应空实例表。
3. [`walked`](../../../SHITalgebra/Derived/L1/L1StaticWalk.lean) 保证已获授权的整槽片段可以补齐实例清理请求。顺序后段接收唯一候选，末端分支可各自清理。这里按生成的控制树判断，源码分支若已把后段分别放入两臂，也能适用。

整槽判定要求普通创建无指定物理布局，且清理键已获准。带物理窗口的片段走下文的窗口检查。未覆盖的组合仍回到完整检查。该结论没有抹去任意任务调度、所有外部输入或具体存储布局。

在仓库根目录运行 `lake build` 后，可核对 [L1StaticTests](../../../Tests/L1Static.lean) 的任意长度证明与回退反例。

```powershell
@'
import Tests
open SHITalgebra L1StaticTests L1.Metadata.Static
#eval decideProgram [7,9,11] [8] L1FamilyTests.caller (combined [] [1,2])
#eval decideProgram [7,9] [8,11] L1FamilyTests.caller (combined [] [])
#eval [L1UnifiedViewsTests.layout,L1MetadataTests.swapped].map fun l =>
  (decideProgram [9] [] L1.Unified.discard (view l), accepts [9] [] L1.Unified.discard (view l))
#print axioms exact_result
#print axioms accepts_e
#print axioms all_lengths
#print axioms take_all
#print axioms no_grant
'@ | lake env lean --stdin
```

#### 循环回边

即使名字和槽号在回边处相同，若一轮中先释放再同槽创建，清理键仍可能从 11 换成 12。首轮可以执行，第二轮却需要不同的清理请求。

静态判定使用一个充分条件。E 检查回边是否恢复入口的资源状态。另在每个循环体的同一路径上，要求所有创建都在释放之前。允许读写、移动和清理临时资源。内层循环通过检查后，外层可以直接沿用它的入口实例表。

- [`Effect.restore`](../../../SHITalgebra/Derived/L1/L1StaticBackedge.lean) 对比入口和回边处仍存活的槽。先忽略所有者名，保留行的顺序及清理信息，再用 E 的唯一所有权恢复名字，得到完整实例表相等。载荷可以变化。
- [`profile_same`](../../../SHITalgebra/Derived/L1/L1StaticSpan.lean) 保证擦除输入前后的检查条件一致。即使样本为空，元素块也按可能创建和释放处理。因此容器操作后再创建无关局部值也可能得到 `none`，由完整检查判定。
- [`L1StaticLoopTests.all_rounds`](../../../Tests/L1Static.lean) 对容器循环样例证明任意输入长度及任意有限轮数的源轨迹都可在降级计划中回放，并满足出口清理要求。这里不判断循环终止性。

下列两次回放分别执行零轮和两轮。输出依次包含请求列表、根槽 20 和元素槽 100、102 的世代。两轮共发出六次元素清理请求 22，最后才是调用者的请求 14。移走根却未归还会被拒绝，先清理元素再创建局部值的两个例子均回退且通过完整检查。

```powershell
@'
import Tests
open SHITalgebra L1StaticLoopTests L1.Metadata.Static
#eval replay [1,2,3] 0
#eval replay [1,2,3] 2
#eval check (loopOf (.step [.move 2 8] again))
#eval [mixed [],mixed [1,2]].map L1StaticLoopTests.check
#print axioms Effect.restore
#print axioms profile_same
#print axioms walked
#print axioms exact_result
#print axioms accepts_e
#print axioms all_rounds
'@ | lake env lean --stdin
```

#### 分支汇合与公共后段

循环中，一臂使用动态容器并交回根，另一臂创建并清理局部值。两臂都执行 `continue`，随后共用一次循环条件读取。读取不释放任何槽，而回边必须恢复入口，所以在汇合处存活的槽都来自入口。两臂的临时资源数量和实际请求序列可以不同。

- [`split_join`](../../../SHITalgebra/Derived/L1/L1StaticJoin.lean) 沿顺序组合传递活槽包含关系。没有创建的分支可直接从操作推出包含关系。可能创建时，判定会检查能否借助外层出口和相邻片段推出它。已核准的内层循环对外保留原表。
- [`Effect.agree`](../../../SHITalgebra/Derived/L1/L1StaticBackedge.lean) 要求前段每条路径中创建先于释放，保留入口中仍存活的槽及其清理信息和相对顺序。共同出口的唯一所有权确定名字。[`joined`](../../../SHITalgebra/Derived/L1/L1StaticJoin.lean) 据此证明去重后只有一张候选表，公共后段可检查一次。末端分支无需共用后段，仍能分别生成清理请求。

若两臂各自创建槽 20 并移给同一名字 7，随后在公共后段释放 7，静态条件无法证明该槽来自入口。`freeCheck` 依次显示静态条件、E 的基础检查和实例清理请求组装的结果。两臂的清理键分别为 9 和 8 时，基础检查通过，组装拒绝。都为 9 时，组装通过。两例都保留完整检查。

在仓库根目录执行 `lake build`，再运行以下命令。[样例](../../../Tests/L1Static.lean)中的 `all_inputs` 覆盖任意容器输入。两次回放交换分支顺序，请求序列分别为 `[22,22,24,14]` 和 `[24,22,22,14]`，根槽 20、局部槽 60、元素槽 100 的世代均为 1。

```powershell
@'
import Tests
open SHITalgebra L1StaticJoinTests L1.Metadata.Static
#eval L1StaticLoopTests.check (choose [1,2])
#eval replay [1,2] [true,true,true,false,false]
#eval replay [1,2] [true,false,true,true,false]
#eval [8,9].map freeCheck
#print axioms Effect.agree
#print axioms joined
#print axioms exact_result
#print axioms accepts_e
#print axioms all_inputs
'@ | lake env lean --stdin
```

#### 物理窗口与容器交接

两次窗口之间，容器可以暂时创建、弹出和清理任意数量的局部元素，再把根交给新名字。静态检查可以擦除容器输入，但要保留窗口事件和全部活槽的布局。即使第二次只访问根，相邻存储块也不能悄悄换位置。

- [`audit`](../../../SHITalgebra/Derived/L1/L1StaticAudit.lean) 先根据声明补入清理请求并核对 E 计划，再对生成的计划按推断布局检查连续性。[`pinned`](../../../SHITalgebra/Derived/L1/L1StaticWindow.lean) 结合已有的 `observe` 和 `pin` 检查，证明固定布局后仍与所有者表对应。
- [`container` 和 `audit_same`](../../../SHITalgebra/Derived/L1/L1StaticWindowInputs.lean) 分别在声明和推断两张表上证明，容器输入换成空样本后，出口实例表和窗口判定保持一致。`audit_exact` 把窗口判定接回 `Fragment.lower`。具体计划仍按真实输入生成。
- [`input_shape_at`](../../../SHITalgebra/Derived/L1/L1UnifiedInputs.lean) 保证从任意入口擦除容器输入时，当前出口的有无保持一致。两臂都到达时，[`pass_branch`](../../../SHITalgebra/Derived/L1/L1StaticAudit.lean) 证明两轮检查对整个分支通过，等价于两臂从同一入口分别通过。单臂到达时保留该臂的检查。实际回放只执行选中臂的清理请求。
- `takeLast` 分开检查成功与空两个出口。成功时，[`Rows.taken`](../../../SHITalgebra/Derived/L1/L1StaticWindowRows.lean) 证明两次移动及前缀清理后，末元仍占预留槽并保留元素契约。[`Effect.agree_added`](../../../SHITalgebra/Derived/L1/L1StaticBackedge.lean) 把这条新记录与沿用入口布局的旧槽分开比较。空臂只交回根。[`taken`](../../../SHITalgebra/Derived/L1/L1StaticWindowInputs.lean) 证明同一出口内替换输入不改变两轮检查的结果。
- 固定片段允许分支、循环和调用。带可变输入时，前段可由 `step`、`view`、`container`、`takeLast` 和嵌套的 `branch` 组成，每条路径可接不受擦除影响的固定后段。普通声明中的清理键须在父环境获准。更一般的控制流组合见下文。

在仓库根目录执行 `lake build` 后可复现 [L1StaticWindowTests 和 L1WindowBranchTests](../../../Tests/L1Static.lean)。保持布局、移动相邻块、替换根布局依次得到 `some true`、`some false`、`some false`。原来回退的 `nested` 两例现分别得到 `(some true,true)` 和 `(some false,false)`。`all_lengths` 覆盖左右臂各自任意长度的输入。只给第一窗口提供布局、右臂移动相邻块时，`wrong_right` 证明任意长度都被拒绝。选左臂和右臂回放分别发出 `[22,14,18]` 和 `[22,22,22,14,18]`。

在 [L1WindowTakeTests](../../../Tests/L1Static.lean) 中，`all_inputs`、`moved_last` 和 `moved_empty` 对任意输入成立。以下四例依次检查空输入、非空输入、成功臂将末元从地址 300 移到 400、空臂移走相邻块。静态判定和完整检查应先接受两例，再拒绝两例。回放空输入时不会清理占位值。回放 `[1,2,42]` 时先清理前缀 100、101，调用者读到 42 后依次清理末元 13、根 12 和父分配器 11。

```powershell
@'
import Tests
open SHITalgebra L1StaticWindowTests L1.Metadata.Static
open L1UnifiedViewsTests (layout)
open L1MetadataTests (neighbor swapped)
#eval [layout,neighbor,swapped].map (decision [1,2,3])
#eval L1StaticWindowTests.replay []
#eval L1StaticWindowTests.replay [1,2,3]
#eval [layout,swapped].map fun l =>
  (decideProgram [7,9,11] [] L1FamilyTests.caller (nested l),
   accepts [7,9,11] [] L1FamilyTests.caller (nested l))
#eval [true,false].map L1WindowBranchTests.replay
#eval [layout,neighbor,swapped].map fun l => L1WindowBranchTests.decideBody (L1WindowBranchTests.deep l)
#eval [L1WindowTakeTests.body .empty, L1WindowTakeTests.body (.last [1,2] 42),
  L1WindowTakeTests.body .empty 400, L1WindowTakeTests.body (.last [] 42) 300 neighbor].map
    L1WindowTakeTests.check
#eval [L1.TakeLast.Input.empty,.last [] 42,.last [1,2] 42].map L1WindowTakeTests.replay
#print axioms Physical.taken
#print axioms L1WindowTakeTests.all_inputs
#print axioms L1WindowTakeTests.moved_last
#print axioms L1WindowTakeTests.moved_empty
#print axioms Physical.pass_branch
#print axioms L1WindowBranchTests.all_lengths
#print axioms L1WindowBranchTests.wrong_right
#print axioms Physical.audit_same
#print axioms Physical.audit_exact
#print axioms exact_result
#print axioms accepts_e
#print axioms L1StaticWindowTests.all_lengths
#print axioms L1StaticWindowTests.neighbor_moved
'@ | lake env lean --stdin
```

#### 窗口跨控制流的静态判定

[新增判定条件](../../../SHITalgebra/Derived/L1/L1StaticWindowFlow.lean)和原有条件取并集。`audit_flow` 证明在覆盖范围内，把动态输入换成样本后，两轮检查的接受性不变。[总入口](../../../SHITalgebra/Derived/L1/L1StaticProjection.lean)沿用 `exact_result` 和 `accepts_e`，实际回放仍使用原输入。

| 组合 | 需要保留的事实 |
| --- | --- |
| 显式作用域 | 正常离开时恢复外表。提前返回沿原出口交接，不执行跳过的后段。 |
| 调用 | [逐出口比较](../../../SHITalgebra/Derived/L1/L1StaticWindowPair.lean)保留实参与返回实例。成功和失败分别检查交接后的后段。 |
| 循环 | [回边](../../../SHITalgebra/Derived/L1/L1StaticWindowCycle.lean)须是有授权的直线整槽代码，先创建再清理。声明表和推断表都恢复入口，零轮路径仍须检查。 |
| 普通并行、并行返回 | [调度证明](../../../SHITalgebra/Derived/L1/L1StaticWindowSchedule.lean)只规范化已核准的整槽读写，完整保留前段准备、后段移交和清理。 |

本轮范围由 `flow` 和 `cycles` 给出。除表中组合外，可穿插普通步骤、直接调用、能力请求、窗口、容器、取末元和条件分支。新路径没有处理任意递归、通道和复杂词法语句。回边内部打开窗口、含分支或嵌套循环时，若原有判定也未覆盖，仍返回 `none`。具体模型可以用原输入继续检查。对只有未知输入的编译器，`none` 不能作为放行依据。

在仓库根目录执行 `lake build` 后，用以下命令核对 [L1WindowFlowTests](../../../Tests/L1Static.lean)。五例按作用域、循环、调用、并行、并行返回排列。每个结果依次给出静态判定和完整检查。保持布局时五例都通过，移走仍存活的相邻块时五例都拒绝。去掉声明中的初始布局后，`boundaries` 对前三例的任意元素序列证明相同结论。回边中打开窗口的两例分别得到 `(none,true)` 和 `(none,false)`。

```powershell
@'
import Tests
open SHITalgebra L1WindowFlowTests L1.Metadata.Static
open L1UnifiedViewsTests (layout)
open L1MetadataTests (neighbor)
#eval (samples layout).map L1WindowFlowTests.check
#eval (samples neighbor).map L1WindowFlowTests.check
#eval [layout,neighbor].map (L1WindowFlowTests.check ∘ insideWindow)
#eval replay (looped [1,2] layout) [false]
#eval replay (looped [1,2] layout) [true,true,false]
#eval replay (returning layout)
#print axioms Physical.audit_flow
#print axioms L1WindowFlowTests.boundaries
#print axioms exact_result
#print axioms accepts_e
'@ | lake env lean --stdin
```

### 返回借用与整体替换

[Forms](../../../SHITalgebra/Derived/L1/L1Forms.lean) 复用现有的窗口、直接调用和移交。两个构造都要把生成的 `Body` 送入程序入口，单独展开成功不足以通过资源检查。

- `expand` 处理已解析的无副作用返回视图。按路径提供条件名、实参根和长度，保留实际分支。`sources` 证明展开的候选与 [ReturnView](../../../SHITalgebra/Derived/Storage/ReturnView.lean) 的推导一致且来源可追溯至入口。临时拆分名对使用代码不可见。窗口检查实际长度、权限和越界，结果名不能带到后段。
- `replace` 先以新名字构造右侧，交给一个空过程清理旧树，再把新叶子移到目标名字。`replacement` 证明构造清单与全部新叶子一一对应，并按新树和目标形状逐一配对。当前限于只创建的右侧与已解析的旧树，未覆盖任意含失败出口的表达式。

在仓库根目录执行 `lake build`，再用 PowerShell 回放 [L1MetadataTests](../../../Tests/L1Static.lean) 的正反例。

```powershell
@'
import Tests
open SHITalgebra L1MetadataTests
#eval (moved,replay [8,9] branch [true],replay [8,9] branch [false],replay [9] branch [true])
#eval (replay [8,9] reuse,replay [9] repeated [false], replay [9] repeated [true,true,false])
#eval ((borrow call).isSome,(split 2).isSome,(split 5).isSome,replaceRun build)
#eval ((replay [] (.body (windows swapped))).isSome, (replay [] (.body (windows neighbor))).isSome)
#print axioms L1.Unified.Program.managed
#print axioms L1.Metadata.immutable
#print axioms L1.Metadata.pin_fixed
#print axioms L1.Forms.sources
#print axioms L1.Forms.replacement
'@ | lake env lean --stdin
```

首组的两个分支都释放名字 7、1，分别只请求父能力 9、8（编码为 18、16）。只授权 9 时，即使指定回放第一臂，程序也无法通过静态检查。第二组复用槽 20，依次请求 18、16。零轮与两轮均只在最后清理一次。第三组允许返回首字节与合法拆分，拒绝越界切点 5。整体替换释放名字 `[3,2,3,2]`，请求 `[6,4,10,8]`，区分了同名的两代资源。最后一组交换两个块或仅移动相邻块，都得到 `false`。

### 并发片段与清理契约

`.part (.annotated defs fragment)` 先在原入口检查并行分支、臂内循环、整轮交错、逐指令交错、单槽交接、流水线或接收方提前退出。清单只作用于已核准的片段。普通 `.managed defs body` 是同一入口在 `.body` 上的简写。再次套清单会被拒绝。这里仍按统一入口的父环境请求能力，子环境额外拥有同名能力不能代替父授权。

[MetadataReplay](../../../SHITalgebra/Derived/L1/L1MetadataReplay.lean) 将原片段的每条完整资源轨迹转成一条包含清理请求的回放。`annotated_run` 保持整槽指令序列不变，保留原请求次序，沿原路径处理每个窗口。`Records.request` 证明新键来自当时被释放的实例。`managed_route` 可以从已解析 `Body` 的有限返回路径与处理器执行直接得到 `Output.Run`，再交给 `Program.coverage` 检查前缀和退出。字节事件保留在路径中。尚未证明整槽值与实际字节内容的编码对应。

[TaskContracts](../../../SHITalgebra/Derived/L1/L1TaskContracts.lean) 的入口是 `.tasksWith defs script ok err`。后段独立声明契约。任务根和各词法临时值均须唯一命中声明，已有 `onDrop` 必须一致，同一义务只发出一次请求。启动失败由父侧清理，成功后由子侧清理或在等待后归还父侧。授权位置由任务协议决定。

`Program.tasks_reserved` 证明每条调度路径上的等待义务配平，每个前缀的在途任务之间已知区间两两分离，出口没有保留区间。任务改名保持编号，等待前不能复用同一区间。按任务可能用到的槽收集清单中所有候选布局，包括失败处理和临时槽，因此可能拒绝实际互斥的布局。未提供布局的抽象槽仍按槽号检查。

在仓库根目录执行 `lake build` 后回放 [L1ContractTests](../../../Tests/L1Static.lean)。以下命令也检查定理依赖。

```powershell
@'
import Tests
open SHITalgebra L1ContractTests
#eval allPieces
#eval (run accepted, run L1UnifiedProgramTests.pending, run refused)
#eval outcomes
#print axioms L1.Unified.Program.annotated
#print axioms L1.Metadata.annotated_run
#print axioms L1.Metadata.Records.request
#print axioms L1.Metadata.managed_route
#print axioms L1.TaskContracts.bound
#print axioms L1.Unified.Program.tasks_reserved
#print axioms L1ContractTests.covered
'@ | lake env lean --stdin
```

- 首组为八个合法片段通过，三个错误调度被拒绝。第二组分别回放正常接收、队列尚有一份载荷时断开、连续两次拒发。断开时前两次释放的名字为 `[5,20]`，对应的请求为 `[12,10]`，分别来自槽 51 和 50。
- `outcomes` 显示同一个清理键 9 在子侧为 19，在父侧为 18。临时值在子侧清理、根在父侧清理时得到 `[15,18]`。最后三次分别使用相邻区间、等待前重叠的区间、等待后复用的区间。只有第二种被拒绝。

### 任务共享依赖与句柄移交

[TaskRows.lean](../../../SHITalgebra/Derived/Concurrency/TaskRows.lean) 对照按来源列出任务句柄和按借读边生成临时别名两种表示。一个任务可以读多个来源。句柄移交只改变由谁等待，等待完成后才可撤销该句柄的借读依赖。只保存当前冻结状态无法判断等待后哪些来源可写，反例见 [TaskRowsTests](../../../Tests/Storage.lean)。

[TaskLoans.lean](../../../SHITalgebra/Derived/Concurrency/TaskLoans.lean)把共享来源记成独立的依赖边，同一来源允许多个持有者。运行 `lake build SHITalgebra.Derived.Concurrency.TaskLoans` 可单独复核。

- `transfer_busy` 和 `transfer_return` 说明换名保留对共享来源的限制，目标句柄接手原有依赖。`move_preserves` 复用 `Owner.move_spec`，在原名有主、目标空闲且原名未被借读时，同时保持所有权和边的绑定有效性。
- `writable_after_wait` 给出解除最后一份依赖的判据。`sibling_still_busy` 保证另一任务仍在借读时不会放行写入。`wait_preserves` 说明删除已等待且本身未被借读的句柄绑定后，剩余边仍有有效的绑定。
- `drained_after_schedule` 对满足原有 `TaskScope.emit` 和 `Path` 的调度复用 `exactly_once`。若所有边由本调度成功启动的任务持有，按全部 wait 的任务编号删除后依赖表为空。定理不要求来源互异。

这里的边约束补充任务私有槽的分离检查。以上结论分别针对绑定变换和已接受的调度。[解释器的跨过程推导](../../../Accord/IR/Loans.lean)复用这些边操作，尚未证明任意源码会生成符合上述前提的调度。对照[任务与等待](../../language/README.md#任务与等待)和[未等待即写入的反例](../../../examples/invalid/task-busy.ac)。

### 任务句柄与自动汇合

[L1TaskScope.lean](../../../SHITalgebra/Derived/L1/L1TaskScope.lean) 按每次成功启动的顺序分配作用域内的任务编号。句柄改名保留编号和次序。显式等待消掉对应义务，Ok 和 Err 出口均按逆启动顺序补齐剩余等待。启动失败时在父侧处理原值，保留其他任务的等待义务。

- `protocol` 验证动作顺序。只有仍待汇合的任务可以等待，共享读取还要求该任务允许共享。`exactly_once` 证明成功启动和等待的完整实例列表互为置换，等待编号无重复。
- `wait_authority` 核对成功和失败两条路径。子任务自行清理时需要子侧授权。归还结果时，父侧先等待，再处理并清理原值。启动失败时由父侧清理。普通片段的宿主请求标为父侧，`mark` 将父侧键映到偶数、子侧键映到奇数。
- `prepare` 先检查任务树能否独立结清，`attach_checked` 再接已检查的后段。`Output.run_tasks` 保证选定的任务路径在对应后段有回放时可组成完整回放。

**验证范围。** 每个任务携带一个已解析整槽，可以在本作用域内移动句柄。共享模式限制子任务对该值只读，父任务等待前可通过句柄读它。各在途任务的候选槽集合须分离，包括临时槽和失败处理所用的槽。检查采用子任务先执行的资源投影，资源释放本身不代表等待已经发生。旧并行臂仅含资源动作的部分仍按原契约处理，不会从无标注的字节或整槽操作猜测平台能力。

目前组合点是闭合程序边界。带活资源的普通控制流仍用 [Body](Sequential.md#新-l1-的统一顺序入口) 的已有构造。未覆盖任意语句位置插入任务树、句柄跨作用域逃逸、真实线程同步、调度进展或源码编译器。

在仓库根目录执行 `lake build` 后，用 PowerShell 回放 [L1UnifiedProgramTests](../../../Tests/L1Parallel.lean)。

```powershell
@'
import Tests
open SHITalgebra L1UnifiedProgramTests
#eval replay group [true,true]
#eval replay group [true,false]
#eval replay group [false]
#eval replay moved [true,true]
#eval replay reused [true,true]
#eval handles
#eval auth
#eval reserved
#eval results
#eval combined
#print axioms L1.TaskScope.exactly_once
#print axioms L1.TaskScope.protocol
#print axioms L1.TaskScope.wait_authority
#print axioms L1.TaskScope.prepared
#print axioms L1.Unified.Program.checked
#print axioms L1.Unified.Program.accepts_core
#print axioms L1.Unified.Program.safe_prefix
#print axioms L1.Unified.Output.run_tasks
#print axioms L1.Unified.Program.coverage
#print axioms earlyReturn
'@ | lake env lean --stdin
```

`replay` 依次报告等待列表、出口、带位置的请求、释放名字、槽 10 和 20 的最终世代。等待项的布尔值表示是否由编译器补入。

| 启动结果 | 等待顺序 | 出口 | 请求 | 释放名字 |
| --- | --- | --- | --- | --- |
| 两次成功，第二个句柄改名后显式等待 | 显式 1，自动 0 | Ok | 17、18、18、8 | 1、2 |
| 第一次成功，第二次失败 | 自动 0 | Err | 18、18、10 | 1、2 |
| 第一次失败 | 无 | Err | 18、10 | 2 |
| 两次成功，移动首个句柄后提前返回 | 自动 1，自动 0 | Err | 17、18、18、10 | 1、2 |
| 等待后再次使用相同的句柄名和槽 | 显式 0，自动 1 | Ok | 17、18、17、18、8 | 1、1 |

`handles` 仅前三项通过，覆盖重复等待、旧名复用、覆盖在途句柄、失败后等待及共享越权。`auth` 仅第 1、3、7 项通过，覆盖子任务、失败处理、嵌套清理和后段授权。`reserved` 仅第一项通过。`results` 的前八项通过，缺失交错、队列溢出和绕过拒发三项失败。`combined` 把任务树、接收方提前退出和普通后段串接起来，槽 10、20、50、51 的最终世代分别为 2、2、1、1。
