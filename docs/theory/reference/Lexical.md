# 词法片段与提前退出

[Lean 工程](../README.md) · [查定理](../Guide.md) · [复核记录](Verification.md)

## 新 L1 的词法片段

[L1.lean](../../../SHITalgebra/Derived/L1/L1.lean) 对已解析的整槽语句树给出了第一条双向判定。对任意宿主授权列表和该片段中的任意语句，`accepts_iff` 证明

```lean
L1.accepts host p = true ↔ (E.Capability.check host (L1.lower p)).isSome = true
```

左侧按名字、占用槽和操作契约递归检查，右侧先生成资源操作与能力请求，再交给现有 E 检查。源层的 `scope` 提供初值和可选的清理能力，出口生成释放。独占交接 `lend` 暂时移交给空名字，正常退出时自动移回。分支先读条件再检查两臂，循环在入口和每轮末尾各读一次条件。临时名可以复用，仍被占用的槽不能复用。

- `balanced` 允许入口带有外层资源，证明每条语句恢复入口的所有者绑定与占用状态。写入的载荷可以改变。由此可把完整片段作为一个 `core` 交给 E，见 `accepts_core`。单独的 `core` 只检查资源投影，完整授权仍由 `checked` 核对。
- `Run` 独立描述有限控制选择下的整槽事件序列与能力请求序列。`coverage` 证明同一执行计划可以观察到这两列事件。`safe_prefix` 证明任一这样的整槽前缀可在参考堆上安全执行，`closed` 证明完整退出时所有槽清空，按世代核对创建与释放。

**边界。** 名字、槽号和平台契约由输入给定。条件值被抽象为任意选择，载荷限自然数常量写入。这里只覆盖正常退出并恢复绑定的语句，不含提前返回、永久移交、任意函数调用或部分初始化。不证明算术结果、真实析构实现或从 Accord 文本到这棵语句树的转换。

### Result 的返回与调用者汇合

[L1Result.lean](../../../SHITalgebra/Derived/L1/L1Result.lean) 在词法语句之上增加返回、顺序前缀和嵌套条件。每条路径以返回标签结束。以一个已初始化的整槽 `a` 为例，`Ok a` 和只含普通值的 `Err error` 共用一个结果类型，但在调用者处理它们之前，两个出口的所有者表不同。

| 标签 | 函数出口 | 调用者可见的载荷 | 调用者处理结束 |
| --- | --- | --- | --- |
| Ok | 将 `a` 移给新名字 `ret` | 原槽、原数据、原世代 | 对 `ret` 生成清理 |
| Err | 对 `a` 生成清理 | 无自有槽 | 不再清理 `a` |

降级时按同一标签接入对应的调用者处理代码，随后再汇合。清理所需的能力请求随清理位置移动。`balanced` 对任意合法外层帧证明处理完毕后恢复原表。`checked` 证明从空表出发，源层检查通过即可生成被 E 接受的计划。`at_return` 在处理器执行前核对两条路径的堆状态。`coverage` 和 `closed` 将实际选择的源层资源轨迹接到带授权检查的 E 计划，证明完整退出后按槽和世代结清。

**范围。** 这里复用 `Dispatch.Tag`、`Cases` 和词法语句证明，按已知调用者组合两臂。模型只处理一次单槽交接，未证明任意聚合值的递归返回、跨多层未退出作用域的跳转、独立编译的函数摘要或实际机器代码。条件仍按两种可能检查，选择条件的数值语义不在本实验中。

在仓库根目录运行 `lake build` 后，复现 [L1ResultTests](../../../Tests/L1.lean) 的交接和汇合对照。

```powershell
@'
import Tests
open SHITalgebra L1ResultTests
#eval (observe (call 0) yes .ok, observe (call 1) no .err)
#eval (finish (call 0) yes [.read 2] .ok, finish (call 1) no [] .err)
#eval ((premature (.move 1 2)).isSome, (premature (.free 1)).isSome)
#print axioms L1.Result.checked
#print axioms L1.Result.at_return
#print axioms L1.Result.closed
'@ | lake env lean --stdin
```

成功返回时旧名已解绑，返回名指向槽 10，载荷为 42，世代为 0。失败返回时两名均未绑定，槽 10 已空，世代为 1。调用者处理完毕，两条路径都恰好释放一次。提前汇合的对照结果为 `(true, false)`。两臂都移交同一槽时可以立即汇合，只有一臂移交时必须保留差异。

### 多层作用域与多字段返回

[L1Unwind.lean](../../../SHITalgebra/Derived/L1/L1Unwind.lean) 处理任意有限层仍在活动的作用域。每层可以创建、分配、移动和读写整槽。分支两臂从同一份入口状态分别检查，只有当前路径进入过的作用域能提供返回字段。每条路径以 `Ok` 或 `Err` 返回，两种标签都可携带多个资源。

1. `connect` 逐层匹配返回值与调用者的接收模式，核对普通值、拥有的槽、二元组和变体标签。`connected` 证明配对覆盖两边的全部资源字段。
2. `unwind` 先移交返回包，再按创建逆序清理余下的局部资源。`bridge` 证明具名指令降到槽级后与 `ResultExit.emit` 核准的操作一致。`delivered` 核对原槽、载荷和世代。`ancestor` 保证返回字段依赖的每一层局部分配器都随包移交。
3. 调用者按标签使用返回包，随后清理包内资源。`checked` 证明降级成功时，`E.Capability.check` 接受生成的代码并给出同一份计划。`execution` 对每条返回路径和对应处理器的有限完整执行，证明交接状态与最终清理属于同一条轨迹，能力请求均获授权，结束时所有槽为空且逐世代创建与释放配平。

[L1UnwindTests](../../../Tests/L1.lean) 在外层创建 Arena 和错误缓冲区，中层用 Arena 创建 Pool，内层用 Pool 创建 Buffer 和临时对象。成功时返回 `(Arena, (Buffer, Pool))`，失败时只返回错误缓冲区。下表中数字是指令里的所有者名。

| 路径 | 函数内清理 | 调用者读数 | 调用者清理 |
| --- | --- | --- | --- |
| Ok | 临时对象 4、错误缓冲区 5 | 42 | Buffer 13、Pool 12、Arena 11 |
| Err | 临时对象 4、Buffer 3、Pool 2、Arena 1 | 99 | 错误缓冲区 15 |

在仓库根目录运行 `lake build` 后执行以下命令。两次回放的最后一项都是 `[1, 1, 1, 1, 1]`，五个槽各释放一次。两组判定均为 `(true, false)`。第一组对照完整移交与漏带 Arena，第二组对照两臂独立创建同名资源与一臂误用另一臂的名字。

```powershell
@'
import Tests
open SHITalgebra L1UnwindTests
#eval (released false, released true)
#eval replay false
#eval replay true
#eval (passes caller (fnBody 0), passes missing (fnBody 1 (.pair (.owned 3) (.owned 2))))
#eval (passes caller (sibling [.root 6 60 20 .value]), passes caller (sibling []))
#print axioms L1.Unwind.bridge
#print axioms L1.Unwind.delivered
#print axioms L1.Unwind.connected
#print axioms L1.Unwind.checked
#print axioms L1.Unwind.execution
#print axioms L1.Unwind.ancestor
'@ | lake env lean --stdin
```

**范围。** 从空表开始，名字与槽已解析，调用者处理器已知。条件按两种选择检查，作用域前缀之后的路径都以返回结束。交接包仅使用普通整槽释放。内层出块后接续执行见下一节。

### 正常出块与提前返回

[L1Resume.lean](../../../SHITalgebra/Derived/L1/L1Resume.lean) 用 `scope body next` 表示内层代码与外层后续代码。入口记录外层所有者表与分配历史。每次遇到 `done` 就退出最近一层，只有这条路径会执行对应的 `next`。遇到 `ret` 直接走多字段返回，可移交仍在活动的内层资源。

- `restored` 证明正常出块恢复外层的名字到槽位的映射、活槽、分配器、依赖边和创建顺序。检查器只比较入口与出口记录的有限名字。允许临时移走再移回，交换两个外层绑定会被拒绝。
- `cleaned` 证明清理保留外层槽在**清理前**的数据和世代，因此内层写入对外层仍可见。本层留下的每个活槽清空，世代各加一。
- `checked` 证明生成的计划通过 E 的授权与资源检查。`must_return` 排除函数顶层走到末尾却没有返回的路径。`execution` 对独立定义的每条源路径证明，去掉到达返回点前插入的清理指令，操作顺序恰好等于该源路径。随后用 `Unwind.complete_from` 核对同一计划的返回交接、处理器执行与逐世代配平。

[L1ResumeTests](../../../Tests/L1.lean) 的外层持有 Arena 和 Buffer，内层用同一个 Arena 创建临时槽 30。两条路径都从 E 实际给出的计划取指令回放。

| 路径 | 临时槽 30 | 调用者读数 | 槽 10、20、30 的最终世代 |
| --- | --- | --- | --- |
| 正常出块再返回 Ok | 清理临时资源，外层立即复用该槽 | 42，来自内层写入的 Buffer | 1、1、2 |
| 内层直接返回 Err | 临时资源随 Arena 移交，跳过复用 | 99，来自错误载荷 | 1、1、1 |

在仓库根目录运行 `lake build` 后执行以下命令。`replay` 的第二项是释放的所有者名，两个对照均返回 `(true, false)`，分别检查外层名字错位和内层分配器越界使用。

```powershell
@'
import Tests
open SHITalgebra L1ResumeTests
#eval instructions false
#eval instructions true
#eval (replay false, replay true)
#eval (passes (exampleFn 0 update []), passes (exampleFn 0 [.move 1 6,.move 2 1,.move 6 2] []))
#eval (passes (nested [.alloc 10 70 0 .value 1]), passes (nested [.alloc 10 70 0 .value 7]))
#print axioms L1.Resume.cleaned
#print axioms L1.Resume.checked
#print axioms L1.Resume.must_return
#print axioms L1.Resume.execution
'@ | lake env lean --stdin
```

**范围。** 这是已解析的有限整槽控制流。普通出块采用严格的入口绑定恢复规则，暂不允许新资源替换外层槽后直接接续。后续代码接在每个正常出口，未证明计划大小上界。分支抽象为任意选择。循环中的提前退出见下一节。

### 循环中的提前退出

[L1Loop.lean](../../../SHITalgebra/Derived/L1/L1Loop.lean) 把一个 `while` 降到已有的 E 计划。先执行入口并读取一次条件。循环体可以嵌套分支和作用域，按跳转目的地分别生成回边和出口。只有回边放入 `E.loop`。某个方向没有路径时省略该方向，实际检查失败会拒绝整个程序。

| 到达位置 | 清理与交接 | 下一步 |
| --- | --- | --- |
| 普通内层块末尾 | 恢复本层入口绑定，保留写入 | 执行该块后续 |
| 轮末或 `continue` | 清理仍活动的本轮局部，恢复循环入口绑定与依赖 | 重读条件 |
| `break` | 同样恢复循环入口 | 直接执行循环后段 |
| 条件为假 | 已在入口状态 | 直接执行循环后段 |
| `return` | 从当前状态移交返回包，清理剩余资源 | 进入调用者的对应处理器 |

`checked` 证明生成的代码通过 E 资源与授权检查。`rounds` 对任意有限次回边归纳，同一份计划可以交替走不同的臂。`safe_rounds` 允许停在已完成的任意有限轮内的任一指令后，仍满足所有权和世代约束，无需假设循环最终退出。`execution` 把独立定义的源路径接到同一计划的返回交接、处理器与最终清理。去掉返回前插入的释放，读写和移动等源操作的顺序不变。`must_return` 排除了循环后段直接走到函数末尾的路径，零轮也要有返回值。

[L1LoopTests](../../../Tests/L1.lean) 让槽 30 每轮重用，槽 50 属于内层块。普通出块后将外层 Buffer 从 10 改写为 42。循环后段会重用槽 30，提前返回则把当前槽 30 与 Arena 一并交给调用者。在仓库根目录运行 `lake build` 后可从 E 给出的同一份计划回放。

```powershell
@'
import Tests
open SHITalgebra L1LoopTests
#eval replay zero
#eval replay viaBreak
#eval replay viaReturn
#eval ((plan {sample with body := .step first early}).isSome,
       (plan {sample with body := .step first early, after := .done}).isSome)
#eval ((plan (sample (.step [.move 2 8] again))).isSome,
       (plan (sample again (.step [.move 2 8] stop))).isSome)
#print axioms L1.Loop.checked
#print axioms L1.Loop.rounds
#print axioms L1.Loop.execution
#print axioms L1.Loop.safe_rounds
#print axioms L1.Loop.must_return
'@ | lake env lean --stdin
```

`replay` 依次给出调用者读数、读取名单、释放名单、槽 30 和 50 的最终世代。名字 4 对应条件，名字 1 的读取表示进入循环后段。

| 路径 | 读数 | 条件读取次数 | 进入后段 | 最终世代 |
| --- | --- | --- | --- | --- |
| 零轮 | 10 | 1 | 是 | 1、0 |
| continue → 正常轮末 → break | 42 | 3 | 是 | 4、3 |
| continue → return Err | 99 | 2 | 否 | 2、2 |

两组对照为 `(true, false)` 与 `(false, false)`。第一组让循环体直接返回，再去掉零轮所需的后段返回。第二组分别在 continue 和 break 前移走外层 Buffer 且不归还。

**范围。** 这里的 `Loop.Program` 有一个指定的外层循环，入口是直线事件，后段使用上一节的有限控制流。统一的函数控制流入口见下一节。

### 嵌套循环与函数出口

[L1Control.lean](../../../SHITalgebra/Derived/L1/L1Control.lean) 的 `Control.compile` 接受一棵已解析的 [Loop.Body](../../../SHITalgebra/Derived/L1/L1Loop.lean)。函数体、循环体、循环后段、分支和词法块都使用同一种语法。可以顺序组合多个循环，也可以嵌套任意有限层。

每个跳转目标都有一份期望的资源表。进入循环时，`push` 将目标类型从 `α` 扩为 `Option α`。其中 `none` 表示本层判断点，`some i` 保留外层目标。轮末与 `continue` 必须恢复本层入口表。`break` 恢复同一张表后执行本层循环的后段。后段若再遇到 `break`，退出的是外一层循环。`return` 直接把当前状态交给函数出口，仍可带走内层资源及其分配器。

- `Loop.nested_ok` 与 `Loop.emitted` 按语法树归纳，证明每条边都能到达对应的资源表。`Control.checked` 证明降级成功时，E 的授权与资源检查接受同一份计划。
- `Loop.selected` 对源路径归纳，覆盖零轮、跨轮、跳出和提前返回。`Control.execution` 将任意有限返回路径接到已知处理器和逐世代清理证明。`Control.safe_prefix` 覆盖该路径返回交接之前的各个指令前缀。
- `Control.no_jump` 排除未被循环接住的跳转和缺少返回值的函数末尾。`Control.returns` 证明至少存在一条抽象返回路径。抽象条件可以选择零轮，这个存在性结论不保证实际程序终止。

[L1ControlTests](../../../Tests/L1.lean) 用同一份 E 计划回放不同的分支选择。双层样例中条件名分别为 4 和 3，内层临时资源为 5。内层 `break` 后还要读取 3 并写入外层 Buffer。内层直接返回时，5 随 Arena 交给调用者，沿途的循环后段均跳过。

在仓库根目录运行 `lake build`，再执行以下命令。回放结果依次为调用者读数、读取名单、释放名单、槽 30 和 50 的最终世代。

```powershell
@'
import Tests
open SHITalgebra L1ControlTests
#eval replay sample viaBreak
#eval replay sample viaReturn
#eval replay serial [false,false]
#eval replay triple [false,false,false]
#eval replay triple [false,false,true]
#eval ((plan (sample (.step [.move 3 8] L1LoopTests.again))).isSome,
       (plan (sample L1LoopTests.again (.step [.move 3 8] L1LoopTests.stop))).isSome)
#print axioms L1.Loop.nested_ok
#print axioms L1.Loop.selected
#print axioms L1.Control.checked
#print axioms L1.Control.no_jump
#print axioms L1.Control.returns
#print axioms L1.Control.safe_prefix
#print axioms L1.Control.execution
'@ | lake env lean --stdin
```

| 路径 | 读数 | 槽 30、50 的最终世代 |
| --- | --- | --- |
| 两层分别 continue 后再分别 break | 42 | 3、3 |
| 先走一次外层回边，再从内层返回 Err | 7 | 2、4 |
| 连续两个循环各自 break | 10 | 1、0 |
| 三层循环，从最内层返回 Err | 7 | 1、1 |
| 三层循环，最内层零轮，随后逐层 break | 10 | 2、1 |

最后一组对照为 `(false, false)`。将外层仍持有的 3 移走且未归还时，内层的 continue 和 break 都必须被拒绝。

**范围。** 条件是具名读取，路径按任意选择检查。这里只处理无标签跳转、普通整槽清理和已知处理器。尚未证明按具体载荷决定分支、计划大小上界、独立编译的调用摘要或从 Accord 源码到该片段的转换。
