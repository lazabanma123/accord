# 解释器的跨帧资源证明

[Run.Safety.runSource_sound](../../../Accord/Proof/Soundness.lean)把真实检查入口与 L1 参考解释器连在一起。对任意源码、目标、编译限额和授权，只要 `checkProgram` 成功交出 `program`，任取跟踪开关、步数和分配限额，`runSource` 就等于同一程序的 `run`，而且 `Soundness program trace fuel limit` 成立。无需先假设程序能运行到终点。普通编译与缓存编译得到的 `Executable` 都可直接使用 `Run.Safety.soundness`。

[整表复核](../../../Accord/IR/ResourceCheck.lean)在构造可执行程序时完成。静态分析入口也执行同样的复核。E 的整槽回放使用同一份 `Procedure.code` 上实际路径的 `Op.effects`。单独通过 E 或 `checkProcedures` 只提供部分前提。

| 实际结果 | 可以推出 |
| --- | --- |
| `runSource ... = .ok out` | `Acceptance.runSource_sound` 给出已授权程序、执行过的主过程及其子调用、结果整数和事件。堆配额恢复，主帧所有编号的名字与物理槽为空，容器表、等待义务、未激活列和值栈均已清空。 |
| `runSource ... = .error err` | `Acceptance.runSource_failure` 区分检查拒绝、执行中断和主过程结束后的出口拒绝。已经进入执行的路径仍有证明。 |

## 从入口取出结论

1. `start` 给出实际选中的主过程及初始帧。[Entered](../../../Accord/Proof/SafetyEntry.lean)沿直接调用和完整闭包应用递归进入子帧，使用同一组实参及操作数。部分应用只生成函数值。
2. `frames` 为每个这样的帧给出 `FrameSafe`。它记录入口条件、实际路径、终止或中断时的资源证明。用 `atStep` 可在指令执行前取得[权限、占位、操作数、任务与回放证据](../../../Accord/Proof/SafetyStep.lean)。成功时的后置条件使用同一段回放。
3. `finished` 在主过程主体完成时给出空资源表、恢复的分配额度和可取得的返回值。此时还没有检查 `main` 的结果是否为整数。`success` 还给出整数结果和实际事件。
4. `failure` 区分执行中断与最后的出口检查。[中断归因](../../../Accord/Proof/SafetyFailure.lean)沿直接调用和闭包应用追到实际失败帧。若主体执行完才被拒绝，原因只可能是入口结果类型不对。整槽操作只能因为预算条件不满足而停止。容器移交保留动态的布局、值、容量和下标条件。

### 如何定位循环内的一步

`FrameSafe.observed` 针对 `executeCode` 的实际结果分情况。[History](../../../Accord/Proof/SafetyHistory.lean)从驱动器的正常轨迹或中断前缀构造带位置的记录。扣步、条件弹栈都保留，失败的指令单列为停点。即使还没成功执行过任何指令，也要核对最后一帧。

将记录的指令列写作 `pre ++ op :: post`。改变 `pre` 的长度即可选中同一循环指令的不同出现位置。[Matched.locate](../../../Accord/Proof/SafetyPath.lean)给出这一步的真实前后帧、对应的两个 E 游标和同一份回放中的动作段。每个名字在两端的责任数等于 E 标记加上该位置的端口差额。整个前缀保留共享对象的绑定、载荷、世代和子树。

把该位置的 `here` 交给 [FrameSafe.calls](../../../Accord/Proof/SafetyCalls.lean) 即可追入子过程。深度许可时，直接调用的 `step` 返回某个错误当且仅当子过程返回同一个错误。共享实参在子过程所有受检前缀中受到保护。闭包应用再区分进入前拒绝、只捕获以及完整调用。完整调用也满足同一个错误等价关系，正常归还时子帧已经清空。

## 沿一次执行读证明

1. [procedure_sound](../../../Accord/Proof/ProcedureSound.lean) 按剩余调用深度归纳。每个真正进入的过程都属于同一组受检过程。主过程深度为 1，第 128 层仍有本帧证明。
2. [Walk](../../../Accord/Proof/FrameWalk.lean) 展开顺序、选臂、循环、跳转以及测试中的扣费。每个指令边界都可以将路径切为前后两段，两段在同一个实际帧相接。失败的指令另记在 `Stop`。子调用中断时，父帧的完成前缀不包含这次调用。
3. `Paired.split` 在同一位置截断资源回放。一个计算指令可能对应零条或多条资源动作。前缀有 `Owner.SafeRun`，正常过程另有 `Owner.ClosedRun`。回放允许重新选择创建槽，擦去槽号提示后仍保留名字和动作次序。
4. [Route](../../../Accord/Proof/CallRoute.lean) 对直接调用和闭包应用分情况。真正进入子调用时，对任意替换的子执行函数，整步都等价于用它执行选中的过程和实际参数帧，再执行同一条返回路径。调用前的拒绝与仅保存部分应用都不依赖该函数。
5. [Tracked](../../../Accord/Proof/FrameState.lean) 记录实际帧的扫描范围与腾空历史。由[内存](../../../Accord/Proof/FrameMemory.lean)、[容器](../../../Accord/Proof/FrameStorage.lean)、[其余指令](../../../Accord/Proof/FrameStep.lean)和[跨帧返回](../../../Accord/Proof/FrameReturn.lean)共同保持。入口从空帧开始，证明不需要用户另给栈宽。

## 为什么要核对实际帧

`finish` 只扫描小于 `width` 的编号。人为构造宽度为 0、槽 2 仍有对象的帧，扫描就会通过。[反例和 finish_cleared](../../../Accord/Proof/FrameState.lean) 一起说明了为什么要从入口归纳所有可达帧。实际运行中，未激活的列可以在范围之外，首次接收对象时必须扩大范围。

[任意长度的混合参数](../../../Accord/Proof/MixedEntry.lean)按实际槽比较，允许两个共享参数借读同一对象。共享堆的调用成功返回时，未交出的活槽保持数据和世代。移交或新建且仍活跃的槽恰有一个接收名。独立堆调用须清空子帧。返回值可以携带已交接的资源，所以共享堆子帧的出口无需物理清空。

[子树清理](../../../Accord/Proof/TreeCleanup.lean) 对照实际工作表。深度为正的每个对象退还一个配额并消耗一步，标量与占位不计入。预算不足会得到 `LIMIT`。根对象另由 `memory` 处理。

### 分配额度为什么会恢复

[Quota.Balance](../../../Accord/Proof/QuotaBase.lean)按实际槽计数。对任何足够大的扫描范围，比较前后两端的剩余额度加上所有活槽和其中的子对象数，再扣掉存在的默认堆根。两个共享名字指向同一槽时只算一份。没有设置限额时，两端均为 `none`。这个量只在证明中使用。

- [整槽操作](../../../Accord/Proof/QuotaMemory.lean)创建对象时扣一份，清理根槽时退一份。默认堆自身免费。
- [容器交接](../../../Accord/Proof/QuotaObjects.lean)将独立槽移入父槽的子树，或反向移出。独立槽消失时不退额度。[清理](../../../Accord/Proof/QuotaLocal.lean)真正移除子树时才退回其中的对象数。
- [调用](../../../Accord/Proof/QuotaCalls.lean)共享堆时比较同一份完整物理堆。独立调用从空堆进入，子过程正常归还时重新清空，余额不变。
- `FrameSafe.conserves` 对 [History](../../../Accord/Proof/SafetyHistory.lean) 中的任意已完成段给出守恒，包含中断前缀。[main_quota](../../../Accord/Proof/QuotaSound.lean)由入口和出口均为空推出余额相等。中断时可以仍有活对象，余额无需等于初始值。

[手写 IR 对照](../../../Tests/Checks/CheckQuota.lean)把已计费的子对象开箱到免计费的 0 号名字。原始投影可以闭合，物理堆也能清空，却少退一份额度。[整表复核](../../../Accord/IR/ResourceCheck.lean)以 `RESOURCE_ROOT` 拒绝这种交接，普通列仍可以接收对象。

## 名字何时与 E 对应

解释器里，名字 `x` 可以指向实槽，也可以代表枚举非活动分支的一列。把前者记为 1，再加上 `x` 在占位表里的出现次数，就得到 [count](../../../Accord/Proof/NameBalance.lean)。E 只记录这个名字是否存在。两个只读名字即便指向同一实槽，也各自计数。重复占位、同时有实槽和占位都会把计数推到 2。

[NameBalance.instruction](../../../Accord/Proof/CallBalance.lean) 枚举实际的 `executeOp`。[Paired.names](../../../Accord/Proof/NameSound.lean) 将各步结论沿已完成的前缀组合。对每个名字，在下述调用条件成立时都有

```text
实际计数 − E 中是否有名 = 入口差额 − 前缀中 port 对该名字的净增量
```

例如，未激活列 6 暂时经 `port (free 6)` 交出，E 中没有 6，解释器还留着那一份占位。此时差额为 1。经 `port (create 6 …)` 接回后，差额恢复到 0。这个计算只出现在证明里。

- `Ready` 要求每次直接调用前，本次交接涉及的名字差额均为 0。只用入口和指令前缀即可写出条件。`Paired.ready_iff` 证明它等价于这些调用前实际名字的占用与 E 一致。`Paired.call_names` 还给出成功返回后的对应。
- [调用前提](../../../Accord/Proof/CallDemand.lean)来自通过的 E 回放。先消费实参，再接收结果，所以返回值能复用刚交出的名字。不能覆盖保留的共享名，也不能把两列结果交给同一名字。[类型比较](../../../Accord/Proof/TypeEquality.lean)保证返回布局比较通过就有逐列类型相等。
- `Paired.main_names` 从空主帧出发。只要查到的前缀里没有 `port`，就能直接推出每个名字的对应。E 无名时无实槽也无占位。E 有名时有一个实槽或恰好一份占位，两者互斥。

### 怎样核对端口前提

[NameScan.at_use](../../../Accord/Proof/PortScan.lean) 用同一套分支、循环和提前出口规则检查两种计数。一种检查投影端口与实际名字的差额，另一种将容器和任务所需名字的物理责任数与 1 比较。后者只累计真实增减，跳过 `port`。[Entered.present](../../../Accord/Proof/SafetyStep.lean) 从真实入口推出指令使用前恰有一个活绑定或一个占位。空字段的 `seal` 也要有箱子，字段不能再把箱子本身移进去。任务的条件清理和可选输入允许占位。[手写 IR 对照](../../../Tests/Checks/CheckPresence.lean)检查 `RESOURCE_PRESENCE` 的拒绝边界。

[PortScan.ready](../../../Accord/Proof/PortScan.lean) 把任意长的执行前缀归结到有限的指令树。在每个实际有整槽投影的操作前，核对它用到的名字。`Move` 同时核对源和目标，创建时用的槽号提示不当作名字。纯 `port` 可以暂时产生差额。分支只合并能继续执行的出口。循环测试须保留差额，回边和跳出循环也须与循环入口对齐。提前返回的路径不必加入后续语句。这给出充分条件，未通过核对时仍需分析具体路径。

[PortScan.audit](../../../Accord/IR/PortScan.lean) 按形参权限和返回布局确定直接调用是否接收默认堆。`crosses_eq` 从实际调用与被调方的布局相容性证明入口一致，零号名字同样参加核对。`input_counts` 从 `enter` 的实参装入结果推出这份初值，包含占位只出现一次的证明。`main` 以及 `function`、`worker` 指令显式提到的目标还按空帧核对。`prepare_invoke` 和 `prepare_apply` 将核对结果交给子过程证明。闭包情形所需的目标来源由下述证明给出。

[at_action 和 local_inputs](../../../Accord/Proof/OpInputs.lean) 对尚未执行的下一步也成立。只要实际前缀已经走完，投影就能给出该步各名字的占用要求。同一步内有多个动作时，按已经发生的动作修正重数。[反例](../../../Tests/FrameSound.lean)在投影中成对登记和撤销名字，却在中间读取从未分配的对象。出口能平衡，指令前的端口核对仍会拒绝。

[Memory.progress](../../../Accord/Proof/MemoryReady.lean) 从实际前缀推出整槽创建、读写、移动、释放、占位、动态分配和复制在各自条件下成功。动态分配总能选出空槽。移动和撤销兼容占位，复制占位不花分配额度。读取或写入实际载荷还要排除占位。其余条件按操作包括栈顶标量、任务占用、固定槽空闲、分配额度及清理子树的步数。这些是局部定理的前提。下表先列出原始条件，再说明整表复核怎样排除其中的静态障碍。

[Memory.succeeds_iff 与 fails_iff](../../../Accord/Proof/MemoryExact.lean)也证明了反向。在通过检查并实际到达的指令前，`Memory.Whole` 范围内的原语执行成功当且仅当 `Ready` 成立。这一步中断当且仅当至少一项必要条件不成立。结论针对执行指令本身，不含进入指令前的步数扣减。

| 指令 | 单独使用 `Memory.fails_iff` 时的失败条件 |
| --- | --- |
| `vacant` | 无 |
| 读取 | 名字对应占位 |
| 写入 | 名字对应占位、栈顶缺少标量，或任务占用该槽 |
| 移动 | 源槽作为输入借给了尚未完成的任务。任务句柄本身可以换名 |
| 释放 | 槽仍为任务输入或未等待的句柄，或释放子树的步数不足 |
| `fresh`、`acquire` | 栈顶缺少标量，或创建非根对象时分配额度不足 |
| 固定槽创建 | 除上述创建条件外，还要排除指定槽被占用 |
| 复制 | 复制活对象到非根位置时额度不足。复制占位不消耗额度 |

[Entered.whole_progress 与 whole_failure](../../../Accord/Proof/SafetyStep.lean)消去表中的占位、任务占用、标量和固定槽前提。对于到达指令并扣过步数的受检调用帧，读取、写入、移动与登记占位必定成功。创建、申请及复制活对象仍受分配限额约束，释放仍需有足够步数清理子树。只有这两类额度出现在 `Budget` 中。

程序按自己的类型返回 `Err(e)` 或 `Ok(None)` 仍是一次正常返回。此处的中断是解释器执行该指令返回 `.error`。两者在[嵌套结果样例](../../../Tests/fixtures/active-nested.ac)中分别由正常程序和篡改标签的对照覆盖。

[checkProcedures](../../../Accord/IR/Plan.lean) 在整组过程重排后核对端口，普通降级和增量复用共用此入口。成功返回的 `CheckedProcedures.ports` 保存证明，运行时擦除。[runSource_names 与 runSource_failed_names](../../../Accord/Proof/PortEntry.lean) 直接从 `checkProgram` 的成功结果取得主过程在成功路径和已执行失败前缀上的 `Ready`，无需调用者另交核对证明。缺少主入口时不能构造可执行程序。

[人工指令反例](../../../Tests/FrameSound.lean)在投影中登记列 6、借读、再注销，E 可以闭合。第六个形参带来该列时端口核对通过。改为空入口，实际帧中从未出现过列 6，就会被端口核对拒绝。回归先确认投影和交接槽号两项检查都通过，再核对 `checkProcedures` 对主入口、闭包和工作函数给出的具体拒绝原因。这个反例没有假设前端会生成这段指令。

## 闭包从哪里来

`main` 总要按空帧检查。即便一个程序中根本没有指令构造名为 `main` 的闭包，按名字仍能找到主过程。因此仅凭查表成功或入口核对通过，都不能说明函数值的来源。

[Source](../../../Accord/Proof/Origin.lean) 要求程序某个过程有相应的 `function` 或 `worker` 指令。[Sourced](../../../Accord/Proof/Origin.lean) 同时约束值栈、变量表、结果和堆内树，递归检查捕获值与记录字段。它是证明谓词，执行器不保存来源标签。

1. [普通步骤](../../../Accord/Proof/OriginStep.lean)只能沿已核对指令引入目标。[整槽与字节操作](../../../Accord/Proof/OriginMemory.lean)不会合成函数值。[拥有树和缓冲区](../../../Accord/Proof/OriginCells.lean)在转移、取出和更新时保留来源条件。
2. [调用入口和归还](../../../Accord/Proof/OriginCalls.lean)直接使用执行器弹出的闭包、捕获值和实参。部分应用只追加参数。完整调用由 [route](../../../Accord/Proof/OriginRoute.lean) 取得子帧的 `Prepared`，即使子调用中断也保留这份证明。
3. [runSource_verified 与 runSource_failure](../../../Accord/Proof/OriginSound.lean) 从实际源码结果给出主过程的 `Verified`。每个进入的子过程都有自己的 `Verified`。`Verified.path` 给出成功路径或中断前缀、停点、配对回放与 `Ready`。用 `Paired.locate` 和 `at_site` 取得任一步前后的来源条件，再用 `application` 取得实际动态应用的目标见证。

这里的来源指程序中存在对应的构造指令。可能有多处构造同名函数值，定理不识别唯一源码行，也不要求所有构造位置都执行过。

## 共享读怎样保持对象身份

以[跨层转借](../../../Tests/fixtures/reborrow.ac)为例，调用者拥有 `x` 和 `y`。执行 `relay(x, y, x, 1)` 时，第一和第三个形参借读同一个对象，第二个形参写回另一个对象。子函数再把两个只读形参传给 `add_reads`。返回后，调用者仍可写入 `x`。

| 问题 | 证明依据 |
| --- | --- |
| 哪个名字能写 | [最终权限检查](../../../Accord/IR/Access.lean)覆盖整槽、容器、装拆字段、直接调用和结果列。共享形参不能接收新资源，默认堆不能作为普通堆实参或所有权结果。降级时还检查显式只读的普通值。 |
| 一个名字指到哪里 | [Valid](../../../Accord/Proof/AccessState.lean) 要求每个有效绑定都指向活槽，可写的名字独占它的槽。没有可写名字的活槽受保护，包括子帧完全看不到的对象。单步 `Keeps` 保留只读绑定，以及受保护槽的载荷、世代和子树。 |
| 调用怎样归还 | [入口](../../../Accord/Proof/AccessEntry.lean)按实际参数位置识别同槽共享读。[写回](../../../Accord/Proof/AccessWrites.lean)追踪独占形参、直接结果和复合结果列。[返回](../../../Accord/Proof/AccessReturn.lean)用子过程的权限证明排除为未交出的对象增加所有者。 |
| 调用者原先就能写时怎么办 | [Access.call](../../../Accord/Proof/AccessBorrow.lean) 用同一调用位置的 E 回放排除结果覆盖共享实参名，再用实际子帧证明对象不变。对作为共享实参传入的活对象，成功返回后该名字仍指向同一槽，载荷、世代和整棵子树均相同。 |

[Access.runSource_verified 和 Access.runSource_failure](../../../Accord/Proof/AccessSound.lean) 直接从源码执行结果取得上述结论所需的递归证明。每个进入的子过程都有自己的 `Access.Verified`。失败指令本身不计入成功前缀。[Stop.op](../../../Accord/Proof/FrameWalk.lean) 给出该指令可以紧跟前缀的证据，所以在调用内中断时仍能取得子帧的权限证明。

[Access.interrupted](../../../Accord/Proof/AccessBorrow.lean) 将失败的直接调用分成三种情况。入口就拒绝时，换成任何子执行函数都会报同一个错。已经进入时，要么子过程报错，要么子过程执行成功而归还报错。后两种情况都有 `During`，从进入到中断或返回前的每个子帧指令边界，收到活对象的共享形参仍指向原槽，载荷、世代和子树都没变。父帧的 E 回放只计算成功前缀，不会假设已经执行了归还。

把例子中的调用改为 `relay(x, y, x, 0)` 可以通过静态检查，实际执行停在 `add_reads` 的除零操作。改为 `relay(x, x, x, 1)` 则在 `checkProgram` 阶段因共享与独占重叠被拒绝。

[Access.boundary](../../../Accord/Proof/AccessProjection.lean) 同时切开实际执行和回放。对于端口差额为零的名字，`Image` 把 E 的活槽对应到物理槽和世代，或一份未激活占位。每个这样的逻辑槽至多有一个对应结果。不同逻辑槽落在同一物理槽上时，`Image.alias` 推出两个名字均为共享形参，槽在余下的成功前缀中保持不变。

[手工过程](../../../Tests/FrameSound.lean)单独测试共享缓冲区的元素写入。绕过最终检查直接执行，可以把元素从 7 改为 42，整槽载荷、世代和返回时的名字都未变。投影、交接槽号和端口检查均通过。权限检查拒绝这个过程，接受共享读取和独占写入。该反例只说明单靠原有三项检查不足以约束任意过程，未证明源码降级会生成这段指令。

## 直接调用能否进入

`enter_mixed` 描述装入参数成功后会得到什么。要判断这一步能否成功，需要在执行 `invoke` **之前** 取得证据。

1. [调用检查](../../../Accord/IR/CallCheck.lean)按解释器的查找顺序核对目标、传参方式和单一资源返回位。两个堆实参同名时只允许共享读。
2. [Entry.prepare](../../../Accord/Proof/CallInputs.lean)使用实际走过的前缀和静态可达的下一条指令。E 回放给出每个堆实参恰有一份名字责任，可能指向活槽，也可能是未激活占位。不同名字命中同一物理槽时，写权限的唯一性排除任一方独占。
3. [实参准备](../../../Accord/IR/FrameInputs.lean)追踪默认堆和已赋值的普通变量。要依赖入口堆，必须核对所有可能的入口。主过程和闭包从空帧开始，单独的 `port` 不会创建物理堆。[Entry.inputs](../../../Accord/Proof/InputReady.lean) 逐步核对真实帧，已成功返回的普通结果列也可供下一次写回使用。
4. [值栈下界](../../../Accord/IR/CallStack.lean)按传值实参个数检查剩余栈长。顺序块传递下界，分支先扣掉条件再取较小下界。循环测试从零开始，循环外也不依赖某轮留下的值。这项检查只保证直接调用够用，不判断每条标量指令的操作数类型。手写最终过程若依赖跨循环保留的栈值，可能被保守拒绝。
5. [Entry.enter_ready](../../../Accord/Proof/EnterReady.lean)对实际装入循环归纳。`Entry.dispatch` 需要值栈下界和深度预算。[Stop.op](../../../Accord/Proof/FrameWalk.lean) 在失败现场给出下界，包含隐式弹出条件的影响。只凭一串资源指令推不出这个事实。

[Entry.runSource_located](../../../Accord/Proof/CallFault.lean)从同一程序的检查成功和执行失败出发。若主过程中断，`Located` 沿直接调用逐层给出中断位置。深度达到 128 时调用被预算挡住。深度允许时，真实的 `enter` 一定成功，要么子过程报错，可以继续追踪，要么子过程成功而归还失败。归还异常受下文所列条件限制。间接调用和宿主操作另行处理。

[入口反例](../../../Tests/CallEntry.lean)直接构造最终过程，分别比较静态检查与绕过检查后的原始解释器。源码已有独立的借用检查。

## 闭包何时建立子帧

构造闭包和执行闭包可以相隔许多条指令。最终过程检查在 `function` 和 `worker` 处核对[目标](../../../Accord/IR/CallCheck.lean)。[target](../../../Accord/Proof/ClosureReturn.lean)沿函数值的来源证明，解释器按名字找到的过程满足独立帧约定。闭包可以在内部创建、移交和清理资源，不能依靠 `apply` 直接接收或交回堆资源列。

[实参栈下界](../../../Accord/IR/CallStack.lean)为构造操作保留捕获值，为应用保留新实参和函数值。[captured 和 refused](../../../Accord/Proof/ClosureEnter.lean)排除捕获缺值、找不到目标和装入失败。实参数量不足时保存部分应用，达到约定数量才执行子过程。手写 IR 仍可能传入非函数或过多参数，调用深度也可能耗尽。这三类入口拒绝分别保留操作数或实际目标的证据。

已经进入子过程后，[completed](../../../Accord/Proof/ClosureReturn.lean)从真实参数帧、过程主体执行成功及已有资源证明推出 `EmptyStore` 和 `finish` 成功。这个结论不需要额外的实参复核。若子过程执行失败，[chain](../../../Accord/Proof/ActiveFault.lean)沿混合调用链追到同一个错误，没有要求失败的子帧先完成清理。

[部分应用示例](../../../Tests/fixtures/apply-frame.ac)先绑定 84，再传入除数。配额为 1 时，正常路径只分配并释放一个对象，结果是 42。将除数改成 0，错误为函数体内的 `DIV_ZERO`。

## 子过程交回哪些值

子过程成功结束后，父帧仍可能在 `leave` 中拒绝接收。为避免把成功归还用作前提，[Entry.payload](../../../Accord/Proof/ReturnValues.lean)只要求已经进入子过程，且子过程执行成功。

* [返回布局](../../../Accord/IR/ReturnCheck.lean)按解释器的查找次序定位过程。每个 `gather` 的列类型和顺序都要相符，列号可以不同。没有复合结果与显式交回零列分别是 `none` 和 `some []`。有结果列时，所有完成路径都要经过一次或多次 `gather`。只在循环体里收集一次无法覆盖零次迭代。
* 普通列在收集时必须已赋值。后续单步保留这些变量的存在性，只有新的 `gather` 能改变返回布局。写回变量从形参编号 `i+1` 取值，不用调用者的编号。
* [Entry.status](../../../Accord/Proof/ReturnStatus.lean)还保留调用者的原实参责任、只读形参在出口的绑定和单个资源的接收位。只读空列在出口仍无活绑定。这些事实都包含在 `Located` 的归还失败分支，未假设 `back` 成功。

[对照用例](../../../Tests/CallEntry.lean)使用完全相同的手写过程，分别送进最终检查和未经检查的执行器。第二臂的错误类型、漏收集及缺少普通值都能被区分。手写 IR 多次改变布局，即使最后一次恰好符合约定，也可能被保守拒绝。

| 手工过程 | 静态拒绝 | 原始执行 |
| --- | --- | --- |
| 同一个对象同时传给共享和独占参数 | `CALL` | `ALIAS` |
| 只有堆端口，接收空的复合返回 | `CALL_INPUT` | 缺少默认堆服务 |
| 只在另一条分支或零次循环的循环体中给写回实参赋值 | `CALL_INPUT` | 缺少写回实参 |
| 函数值指向不存在的过程，或要求独立子帧交出资源 | `CALL_CLOSURE` | 函数不存在或退出时遗留资源 |
| 捕获值不足、应用时缺少函数值或实参 | `CALL_STACK` | 缺少操作数 |
| 只有分支条件，弹出后没有普通值可传 | `CALL_STACK` | 缺少操作数 |
| 释放应归还的独占形参或漏交结果 | `CALL_PORT` | 形参未归还、缺少结果对象或返回字段缺少所有者 |
| 把同一资源列归还两次 | `CALL_PORT` | 重复归还同一对象 |
| 释放默认堆再在原处创建对象 | `CALL_PORT` | 调用改动了未移交的对象 |

重复借读、跨块传值、两条分支都赋值、只有继续执行的分支赋值等正例通过检查并返回 42。

## 子过程归还哪些资源

`port (free x)` 在 E 里注销名字，解释器把实际槽留给接收者。`mem (free x)` 在 E 中产生相同的动作，却已经释放了槽。只看 E 的出口为空，不能断言解释器还能交还 `x`。

[出口检查](../../../Accord/IR/ExitPorts.lean)按名字计数。左侧记入堆形参及端口注销的名字，右侧记入端口创建的名字。端口移动在左侧记来源，在右侧记目标。每条完成路径都要满足两项条件。

1. 左侧与「右侧加待交接名」互为排列。待交接名包括只读和独占写回形参、单个结果及最后一次 `gather` 的资源列，不包括转移后由子过程消费的形参。
2. 待交接名没有重复。不同的只读形参仍可以指向同一个物理槽。

分支合并时比较收支之差和资源列，循环回边和跳出也要恢复入口条件。共享默认堆的过程不能改写 0 号名字。首条指令就是无模型且无条件执行的外部调用时，解释器必定在此中断，不要求其后不可达的出口交还资源。可跳过的清理不适用这条例外。

[exact_exit](../../../Accord/Proof/ExitCounts.lean)把完整路径的空回放接到物理帧，证明每个名字的活绑定数加占位数，正好等于待交接表中的重数加默认堆贡献。[service](../../../Accord/Proof/ReturnRoot.lean)另证共享的 0 号名字仍绑定原槽。[progress](../../../Accord/Proof/ReturnProgress.lean)据此证明 `leave` 对形参和复合结果的两个循环均能完成，包括写回未激活的列。若还有占位，只可能出现在单个资源结果的位置。

[resume_iff](../../../Accord/Proof/ReturnLedger.lean)在子帧满足扫描范围条件时证明 `resume` 能成功当且仅当 `Balanced` 成立。现在可以进一步从直接调用的执行路径推出核账必定成功。关键在于区分两类槽。

* 调用者没有移交的活槽允许在子帧中没有名字。子过程必须保留它们的载荷和世代。[coverage](../../../Accord/Proof/SlotWalk.lean)证明出口没有名字的活槽，在入口也已经没有名字。这条性质包含嵌套调用。
* 移交的槽和入口为空的槽，只要返回时仍存活，就必须有名字。[Places](../../../Accord/Proof/ReturnPosition.lean)沿真实的交接顺序跟踪这些槽，证明出口名字与已写回的位置一一对应。两个独占形参可以交换槽，调用者也可以把移交出去的名字再次用作结果名。

[settle](../../../Accord/Proof/ReturnGuard.lean)用这两项事实排除核账失败。[transfer](../../../Accord/Proof/ReturnProgress.lean)直接用于失败路径，无须假设 `leave` 成功。此处只剩单个资源结果被标为未激活这一种错误，复合结果允许的占位可正常归还。手写 IR 可以把未激活列作为单个结果交出。普通复合返回中允许这种列，不能在所有返回上统一禁止占位。

## 单个资源结果依赖哪些输入

[Activation.inspect](../../../Accord/IR/Activation.lean)从单个资源结果反向查找可能传入占位的名字。沿移动追到来源，条件分支取并集，循环提出一组名字后再核对每个操作。返回 `none` 表示暂时不能给出保证，`some []` 表示没有输入要求。其余名字只在对应堆形参时约束调用者。

[Changes](../../../Accord/Proof/Changes.lean)记录一次成功执行可能新增的占位和可能改写的变量。[back_block](../../../Accord/Proof/ActiveBlock.lean)和 [missing](../../../Accord/Proof/ActiveSource.lean)把归还时的占位逆推过真实执行路径和调用入口，定位到具体实参。[back_ready](../../../Accord/Proof/CallFault.lean)据此证明，若分析给出保证、有关实参没有占位且子过程主体执行完成，直接调用的归还必定成功。

[交换反例](../../../Tests/CallEntry.lean)中，子过程把 `y` 写回 `x`，把原来的 `x` 作为单个结果交出。只有 `y` 为空时可以正常返回 42。只有 `x` 为空时，原有过程检查通过，但解释器拒绝归还。下面另行复核每个调用点的输入条件。

## 调用处如何排除空列

以 [嵌套结果](../../../Tests/fixtures/active-nested.ac) 为例，`Err(9)`、`Ok(None)`、`Ok(Some(x))` 都能正常执行。只有最后一条路径把 `x` 交给 `pass`。如果把 `None` 的标签改成 `Some`，原本保留给载荷的空列就会作为实参传进去。此时主体可能完成，归还单个资源时却因缺少活对象而中断。

[Active.infer](../../../Accord/IR/ActiveCalls.lean) 为整份过程表提出各过程可能收到的空列、可能返回的各组列。每组同时记录已知的整数和可能未激活的载荷。读取变量、压入整数再判等时，[分支规则](../../../Accord/IR/ActiveFrame.lean)只排除与实际判定矛盾的情况。变量改写会撤销相应事实。没有可用标签时保留所有可能。算法不认识 `Option`、`Result` 或固定的变体顺序，见[自定义枚举](../../../Tests/fixtures/active-reversed.ac)。

`Active.validate` 独立复核每个过程。传入的空列及相关实参事实必须有对应的入口行，单个资源结果必须有活跃性证据，所有返回情况都要被表覆盖。候选搜索有步数限制，达到上限仍要通过复核。[delivered 和 before](../../../Accord/Proof/ActiveSound.lean)用实际的执行深度归纳，分别验证子过程已完成时的返回行和调用点之前的状态，无须假设递归必然终止。

[direct_return 和 runSource_chain](../../../Accord/Proof/ActiveFault.lean)把这一复核用于真实调用。当 `checkProgram` 成功时，深度预算内的直接调用能进入，子过程主体完成后也能交回结果。若源码执行中断，沿直接调用和闭包应用可追到预算、条件、闭包的值种类或参数个数、非调用指令，或主过程完成后的结果种类及分配限额检查。统一定理再通过额度守恒排除最后一种。

[带标签的实参](../../../Tests/fixtures/active-argument.ac)把 `Option(Owned(i32))` 夹在两个普通整数中，分别传入 `None` 和 `Some(x)`。[实参规则](../../../Accord/IR/ActiveArgs.lean)只记录连续压入的整数或变量。普通值按弹栈后恢复的顺序定位，资源列不占值栈，标量写回从调用者的变量表取得。[stack_order 和 enter_values](../../../Accord/Proof/ActiveScalars.lean)从实际 `popArgs`、`enter` 证明每条已记录事实成立。入口按行把这些事实与空列保存在一起。没有空列的调用共用一条不带整数条件的行。

当函数原样转发另一个过程的复合返回值时，[gather](../../../Accord/Proof/ActiveLocal.lean)把每个候选行的标签和占位一起带到出口。例如 [make](../../../examples/allocator.ac) 的成功标签对应有值的分配结果。把所有行的占位取并集会丢掉这个关系。一次提前返回仍要核对返回行、写回及此前的读写，但不会把这条路径带入后续语句。

[分支返回](../../../Tests/fixtures/active-exit.ac)还检验另一种情况。调用者直接把 `Hit(x)` 中的 `x` 返回，空分支改为创建新资源。沿出口正向核对可以排除单个资源结果为空。若正向分析保留了过多候选，还可用前述逆向实参条件。[active_exit](../../../Accord/Proof/ActiveFault.lean)接受任一种证据。

### 枚举标签经过循环还有效吗

[循环样例](../../../Tests/fixtures/active-control.ac)先取得一份嵌套结果，再修改计数器，最后才拆开结果。三个入口分别经过一次循环、零次循环和一次 `continue` 后再 `break`。只有 `Ok(Some(x))` 会调用 `pass(x)`。

[循环不变量](../../../Accord/Proof/ActiveInvariant.lean)从入口的空列和未被改写的整数事实出发。先试算本层的一轮，若正常出口出现新的空列组合，用这些行扩充入口候选。试算遇到内层循环就停止补行，避免层层重复展开。随后复核条件和整个循环体，每个回边都必须被某一入口行覆盖，保留它要求的整数事实。

复核时，内层循环的正常出口由它自己的不变量覆盖。内层的 `break` 和 `continue` 只影响内层，`return` 不产生回边。当前层直接跳出、继续或无法验证候选时，仍回退到该层的写集上界。[iteration](../../../Accord/Proof/ActiveReport.lean)证明该包含关系对任意轮次成立。[向量换绑](../../../Tests/fixtures/active-loop-rebind.ac)在外层每轮读取后替换向量，下一轮仍可读取。[反例](../../../Tests/CallEntry.lean)让内层把有效资源换成空列，下一轮的读取必须被拒绝。

其他循环或检查失败时，先合并入口与循环内直接产生的占位，再核对所有移动和复制是否仍落在这个集合内。若不成立就包含所有可能的目标。[closed_holes](../../../Accord/Proof/ActiveInvariant.lean)证明两种上界都覆盖每次传递。[Flow](../../../Accord/Proof/ActiveSend.lean) 将逐条执行的上界沿真实指令序列拼接，包含走到 `break`、`continue` 之前执行的调用。

[对照测试](../../../Tests/Checks/CheckProjection.lean)把计数器写回改向内层标签，或在循环条件、循环体中把该标签改为 `Some`。三种修改都能让未激活的载荷流入 `pass`。普通过程检查通过，解释器在归还时报告 `MATCH`，额外复核均拒绝。

## 整槽读写如何排除占位

投影里的名字可以对应活对象或占位。两者都可以移动或撤销，但读取和写入载荷必须有活对象。[按形参位置记录的写回](../../../Accord/IR/ActiveFrame.lean)只把出口可能为空的形参映射回对应的实参名。形参和实参的编号可以不同。复核时逐个检查可能为空的形参，删掉一项会使复核失败。复制标签、移动和复制资源时，各条候选行分别传递相应的事实。

[ArgTrace](../../../Accord/Proof/InputWriteback.lean)沿实际的参数归还顺序记录写回。共享形参只能恢复原有空列，独占形参可以交回新空列。同一变量多次写回时以最后一次为准，结果列再次写入时丢弃之前的事实。[adjusted](../../../Accord/Proof/ActiveUpdate.lean)和 [refreshed_fits](../../../Accord/Proof/ActiveIncoming.lean)把同一路径上的标量标签与资源列一起带回调用者。移动、释放后用名字计数排除残留占位，因此重新使用同名变量不继承原来的空列。

[反例](../../../Tests/CallEntry.lean)让子过程交回空列，标签为 1 时调用者绕过读取。将标签改成 0 后，原过程检查仍通过，实际执行停在读取。此时清单包含名字 2。将载荷也改为活对象后，调用者成功读到 42，清单为空。

[报告](../../../Accord/IR/ActiveCalls.lean)的 `unresolved` 列出仍可能在占位上执行整槽读写的名字。一个名字出现在清单里，只表示至少一处没有排除这种可能。即使清单非空，仍可使用其他名字的结论。[before](../../../Accord/Proof/ActiveSound.lean)沿实际执行前缀证明，读写时遇到占位的名字必定在清单内。失败链上的本地指令也带有这一结论。

[read_progress 和 write_progress](../../../Accord/Proof/ActiveFault.lean)把这个结论与端口核对合用。在已复核、可达的调用帧内，若名字未列入清单，整槽读取必定成功。写入还需要栈顶是标量，且任务未占用该槽。上述结论不覆盖容器字段或元素访问。

可执行程序要求 `Active.check` 通过且每个过程的清单为空。实参或返回行无法验证时报 `RESOURCE_RETURN`，未能排除整槽读写、访问容器或操作任务句柄时使用占位则报 `RESOURCE_INACTIVE`。整槽输入和任务复核分别报 `RESOURCE_INPUT`、`RESOURCE_TASK`。连续接收复合返回值时，保留未被写回的标签，将旧行与新行配对。配对超过 1024 项时合并旧行的全部可能空列，丢弃旧标签。这个上限只影响分析精度。循环覆盖标签或无法识别值栈运算时也可能丢失行之间的关系。复核失败只说明缺少这项保证。

[Before.verified_site](../../../Accord/Proof/BeforeWalk.lean)从实际到达的位置恢复执行前缀、调用路线和权限。分析只使用这些位置上的结论。分支汇合时分别保留两侧的整数事实和返回行。若自动清理没有写回整数也不会新增占位，它会保留已经由 `gather` 确定的列。这个结论需要子调用遵守返回约定。

### 整槽写入还需要什么

[操作数复核](../../../Accord/IR/OperandSafetyCalls.lean)只跟踪资源操作所需的标量和函数来源。形参、返回列、受保护字段各有候选，使用前必须核对构造和调用。候选可以丢失，不能只凭类型名或栈高度认定一个值是标量。[捕获与装参](../../../Accord/Proof/OperandSafetyCapture.lean)把弹出的各项按实参顺序追加到已有环境。传入的函数如果已有自己的环境，摘要只将该项记为未知。[闭包应用](../../../Accord/Proof/OperandSafetyApply.lean)按实际参数个数区分继续捕获与进入子帧，还可以跟踪返回的函数值。没有名字来源的过程不会成为间接调用的目标。

[循环局部值](../../../Accord/Proof/OperandSafetyLoop.lean)只继承能被测试条件和正常回边共同保持的入口种类。两边都能继续时只保留共同的事实。仅一边能继续时采用该边的结果。提前返回不向下一轮提供局部值，嵌套循环与显式跳出、继续暂按未知处理。临时栈、条件标签和初始堆标志不会跟着继承。[回归测试](../../../Tests/Checks/CheckOperandSafety.lean)在第一轮写回整数 3，第二轮成功用它创建对象。改为写回空记录，整槽投影和值栈高度不变，整表复核报 `RESOURCE_INPUT`。

例如下面这个程序在内层循环直接用外层变量创建对象，仍可能收到 `RESOURCE_INPUT`。即使没有容器和局部借用，循环入口也需要满足同样的标量前提。可以像[按行构造示例](../../../Tests/fixtures/loan-matrix.ac)一样，用独立函数的标量形参接收初值。

```accord
fn main = () -> i32 {
    let start = 0;
    while start < 9 {
        let limit = start + 3;
        while start < limit {
            let p = heap.new(start);
            start = p.read() + 1;
        }
    }
    42
}
```

当前搜索先尝试标签 0 的分支关系。不满足这个猜测的安全过程可能需要更精细的分析。

[inputs](../../../Accord/Proof/OperandSafety.lean)在实际走到某条指令时给出所需的栈顶标量，固定槽创建还给出槽为空的结论。证明覆盖直接调用和闭包应用。[字段不变量](../../../Accord/Proof/Origin.lean)递归进入记录、闭包捕获和存储树，默认的函数来源证明不要求字段为标量。

[任务复核](../../../Accord/IR/TaskSafety.lean)按任务句柄与借读来源跟踪等待义务。移交句柄会一起移交义务，源对象在等待前不能被移走、改写或释放。未传给子帧的外部槽由子帧访问权限保护。[before](../../../Accord/Proof/TaskSafety.lean)将这份静态摘要对应到实际帧的待处理任务。两个任务可以同时只读同一个源。句柄经子帧再次返回时仍保留原借读。对同时消耗多列的过程，按每个实参的进入次数和端口差额分别排除仍留在该名字下的任务。这个结论适用于解释器的任务表，不承诺真实调度器的活性。

### 装入后再取出的列

[装入检查](../../../Accord/IR/FrameInputs.lean)与调用准备共用同一份普通变量和默认堆信息。装箱和追加所需的普通字段必须在所有到达路径上已经赋值，移交资源时必须能定位默认堆。[Entered.packing](../../../Accord/Proof/SafetyPacking.lean)用可写名唯一性、保留名字和任务空闲性，排除把自身、默认堆或任务仍占用的对象移入容器。允许合法的未激活列。

[AtStep.seal_iff 和 append_iff](../../../Accord/Proof/SafetyStep.lean)进一步给出实际执行前的充要条件。装箱只需目标槽还没有存储树。追加只需合法的布局标量、对齐与容量。普通字段是否有值和资源移交是否合法都已由检查保证。

[StoredShape.width](../../../Accord/IR/StoredShape.lean) 约定每条记录中必须活跃的前缀长度。共享存储树的过程使用同一边界，可以保护所有列、放开末尾若干列，或放弃对存储内容的假设。例如放开末尾两列时，四列记录只保护前两列，六列记录保护前四列。候选来自开箱指令，仍要逐个核对实际装箱点。可能重排元素的操作只能使用对任意位置都成立的约束。

[嵌套存储不变量](../../../Accord/Proof/AggregateSafetyShape.lean)递归检查每个对象的内部记录。[装入与取出](../../../Accord/Proof/AggregateSafetyTransfer.lean)保持该不变量。[跨调用传递](../../../Accord/Proof/StoredStable.lean)按实际使用的存储树衔接父帧与子帧。[stored_step](../../../Accord/Proof/ActiveStored.lean)由此限制开箱和取元素可能新出现的占位。分析信息只存在于检查阶段。

[分组候选](../../../Accord/IR/ActiveCalls.lean)沿直接调用的两个方向连通读写同一存储树的过程。主入口、函数值和任务目标采用同一初始规则。检查器逐个复核所有过程，检查每个分组条目、入口和直接调用。分错组不能提供进入子帧所需的输入行。[Bound.admitted](../../../Accord/Proof/ActiveSend.lean)从真实输入行恢复规则一致性。即使主程序没有使用某个导入的函数，该函数也必须通过检查。分组表只用于静态复核。

[装箱标签](../../../Accord/Proof/StoredTag.lean)提供一条可选约束。直接含有空列的记录，在可空区域的首列必须存有同一已知整数。整行保护或未保护时取记录首列。这个条件递归施加到子记录。装箱时前面的字段不改变标量，开箱时还须排除后面的字段覆盖标签。向缓冲区追加占位、改写元素或交换位置时不能采用该约束。候选取自实际返回行、整数指令和开箱字段，最多尝试八个不同整数和八个位置边界的组合。每组都要通过整表复核，超出预算的输入可能被保守拒绝。

[记录尾部](../../../Accord/Proof/AggregateSafetyShape.lean)给出另一种证据。若装箱可能引入空列，记录必须以普通值结束。在它之后可以追加活的资源对象，再按相反顺序弹出。[Barrier.pop](../../../Accord/Proof/AggregateSafetyShape.lean)证明成功弹出的资源一定不是空列，剩下的记录仍满足同一条件。普通值取自原有布局，解释器不插入额外字段。为使用这条规则，整组过程都不得弹出普通值、覆写或交换元素，也不能直接追加空列。检查器无法证实时仍保留原来的空列上界。

[嵌套枚举](../../../Tests/Checks/CheckVecRecords.lean)把 `Tree(Pools)` 和 `Empty` 存入同一向量。弹出的 `Empty` 外层对象有效，内部两个缓冲区位置仍是空列。[反例](../../../Tests/Checks/CheckPresence.lean)先弹走末尾的普通值、把空列交换到末尾，或在末尾追加空列。三者在原始执行中都会读到未激活的资源，整表复核均报告 `RESOURCE_INACTIVE`。

[链表对照](../../../Tests/Checks/CheckPresence.lean)保留 `None` 的空载荷，把标签改成 `Some`，投影仍能闭合，递归开箱前的检查会报告 `RESOURCE_INACTIVE`。[AtStep.root_live](../../../Accord/Proof/SafetyStep.lean)保证所有实际使用的容器根、启动句柄和无条件等待目标都有活槽。[AtStep.launched](../../../Accord/Proof/SafetyStep.lean)还给出顺序模型中启动一定成功，等待表恰好多一项，未激活的可选输入不会登记借读。

## 过程怎样到达返回出口

[ReturnControl](../../../Accord/IR/ReturnControl.lean)在检查时跟踪值栈高度上界和结果是否已写入。`CALL_EXIT` 拒绝漏写结果、残留值栈或没有合格出口的路径。只汇合能够顺序继续的分支，取栈高度的最大值，以及两臂都能保证的结果状态。循环先计算条件并弹栈，正常回边、继续和退出都要符合循环入口的上界。已经返回的分支单独检查。

[指令证明](../../../Accord/Proof/InputSteps.lean)覆盖实际步骤成功时的值栈高度和结果标志。[visit](../../../Accord/Proof/ControlFlow.lean)再沿 `Drive.Visit` 处理条件弹栈及跳转。[end_state](../../../Accord/Proof/ControlFlow.lean)据此证明，从空栈和合法跟踪状态进入受检过程，若主体执行完，则必有明确的返回出口、结果和空栈。这项结论不保证主体一定终止，也不判断返回值的类型。

## 主帧和独立帧如何清空

[Executable](../../../Accord/Interpreter.lean)保存一份擦除的入口证明。构造可执行程序时，[main](../../../Accord/IR/ExitPorts.lean)要求实际查到的主过程不接收堆形参，不向外移交单个资源或资源列。库仍可单独检查，普通函数照常通过端口传递对象。即使是主过程，局部也允许使用端口。[completed_path](../../../Accord/Proof/ExitCounts.lean)取整条路径的端口净变化，覆盖分支、循环和提前返回。

[独立帧](../../../Accord/Proof/ExitLocal.lean)从空堆执行，出口不交付资源。每个名字的重数为零，所以没有活绑定或占位。无名活槽必须来自入口，入口没有这样的槽，所以所有物理槽为空。树表只附着在活槽上。[等待表](../../../Accord/Proof/TaskSlots.lean)中的任务及其借用的输入也必须存活，这条性质穿过封装、解包、嵌套调用和等待。因此两个表也为空。

[main_empty](../../../Accord/Proof/MainExit.lean)只要求主过程主体已经执行到出口，不假设最终检查成功。[main_finished](../../../Accord/Proof/MainExit.lean)进一步证明此时 `finish` 必定成功。如果解释器在这之后拒绝，[after_main](../../../Accord/Proof/MainExit.lean)将原因限制为入口结果不是整数或分配预算未恢复。[main_quota](../../../Accord/Proof/QuotaSound.lean)排除了后一种情况。

## 追踪一个容器元素

[Paired.locate](../../../Accord/Proof/StepSite.lean) 用 `pre ++ op :: post` 指定一次实际执行位置。同一条循环指令可以反复出现。每次都能取出它前后的真实帧、资源游标和这一段回放，包含交接前后两个安全前缀。扣费和弹出条件没有资源动作，仍保留在实际路径中。

[Site.elements](../../../Accord/Proof/ElementMatch.lean) 对已完成的六种元素操作同时给出两侧的后置条件。对普通值，E 不转移名字。对对象和未激活列，压入撤销一项名字责任，弹出恢复一项，其他名字原样保留。物理效果如下。

| 操作 | 参考解释器的保证 |
| --- | --- |
| [压入、弹出](../../../Accord/Proof/ElementTransfer.lean) | 两个方向共用 `InBlock`。块尾存入或取回普通值、空列或完整的对象子树。对象离开原槽后，该槽的名字、数据和子树均撤销。配额不变，块内清理义务的增减恰好等于对象自身及其后代的数量。 |
| [扩容](../../../Accord/Proof/ElementAccess.lean) | 两个存活的块不同，目标原先没有表项。原块交出整个有序前缀，不再持有这棵子树。 |
| 交换、下标读写 | 交换保留元素和重数。下标只能读取或覆盖普通值，写入保留所有对象的清理义务。 |

`InBlock.recover` 把两次交接合起来。只要两次访问之间保留块内容，包括一次成功的扩容，就能取回原始载荷与整棵子树。物理槽号可以改变。[回归](../../../Tests/ElementSound.lean)让槽 5 的对象经过扩容后落入槽 1，资源投影使用槽 17。测试还人为在空槽里放入残留子树，展示为什么需要从实际入口归纳 `Attached`，保证空槽没有子树。

还有一条带前提的局部模拟定理。若步前的帧和 E 状态满足 [Matches](../../../Accord/IR/Fresh.lean)，六种操作结束后仍满足它。该关系要求帧内活名字指向不同物理槽。它不能直接用于两个只读参数共用一槽的帧。上表的物理结论与名字投影各自成立，无需这条额外前提。

### 同一次交接两边各看到什么

[AggregateSafety.at_site](../../../Accord/Proof/AggregateSafety.lean)把成功的元素操作、装箱和开箱与同一段 E 回放对应。用端口差额校正每个名字的责任计数，指令涉及的名字在交接两端都已对齐。[交接与别名](../../../Accord/Proof/AggregateSafetyAccess.lean)给出源、目标和根的物理对应。两个逻辑槽可以表示同一个只读物理槽，这时原槽的世代与整棵树都不变。

[physical_inputs](../../../Accord/Proof/AggregateSafetyAccess.lean)在指令尚未执行时给出活槽和唯一占位的区分，以及接收名字为空的条件。[failure_iff](../../../Accord/Proof/AggregateSafetyReady.lean)把中断精确归结为相应的 `CanSeal`、`CanOpen` 或 `ElementReady` 不成立。这些条件仍包括实际的值、布局、容量和下标。例如，名字合法不能保证下标小于当前长度。

## 底层存储与宿主效果

[AtStep.dependency](../../../Accord/Proof/SafetyStep.lean)证明在 `child` 指令执行前，子块和父块已经绑定到彼此不同的活槽。子块必须是可独占的非根名字。登记一定成功，只能追加可选的依赖轨迹，不改写堆、存储树或名字绑定。这是登记时的结论，不能单独推出任意时刻的父子生存期。

[AtStep.inactive_iff](../../../Accord/Proof/SafetyStep.lean)区分了没有绑定的名字与枚举中的空列。`inactive` 列出的名字必须各有一项责任。检查全部是占位时直接保留原帧。若失败，必有一列能指出仍存活的实际槽。[例子](../../../Tests/Checks/CheckPresence.lean)分别覆盖合法空列、错误标记活对象和缺失绑定。

[StorageSafety.bounds](../../../Accord/Proof/StorageSafetyBounds.lean)覆盖 13 种存储操作。成功读写定长数组时下标在范围内，划分成功时起止点在后备块内且起点满足请求的对齐。划分失败可以返回原游标和失败位。已划分的后备块不能再用作新块初始化。依赖事件给出两个名字的活槽，不能单凭这条事件反推真实分配器的来源。

[StorageSafety.at_site](../../../Accord/Proof/StorageSafety.lean)在任一成功步骤给出执行权限、受保护槽的保持和具体效果。宿主调用和任务登记的结论只描述顺序解释器。文本字节按实际 UTF-8 数组检查。存储描述符、数组和字段打包都按解释器值栈解释。

## 验证边界

`Paired` 保证同一执行路径、指令切分与上述不变量。它没有断言每一时刻物理堆与 E 的槽表逐项相等。比如端口可以暂时移交证明责任，两个共享名字可以指向同一物理槽。中断前缀可以持有活对象，不承诺中断回滚。尚未证明省去端口核对后所有降级结果仍能满足前提。外界任意构造的帧或函数指针不具备上述来源保证。共享证明只涵盖受检 L1 帧的权限。处于端口交接中的名字按差额解释，不能把所有 E 槽当作实时物理地址。证明没有排除每种运行时错误，也没有给出任意业务载荷与投影值的相等性。前端相对源码规范的语义保持、L2 宿主、真实外部调用、并行调度和 C11 生成正确性仍需独立论证。

## 复查

```sh
lake build
lake env lean docs/theory/reference/Interpreter.lean
lake env lean --run Tests/Checks/CheckProjection.lean
lake env lean --run Tests/Checks/CheckOperandSafety.lean
lake env lean --run Tests/Checks/CheckTaskSafety.lean
lake env lean --run Tests/Checks/CheckAggregateSafety.lean
lake env lean --run Tests/Checks/CheckStorageSafety.lean
lake env lean --run Tests/Checks/CheckQuota.lean
lake env lean --run Tests/Checks/CheckPresence.lean
lake env lean --run Tests/Checks/CheckFrames.lean
lake exe accord --heap-limit 2 Tests/fixtures/reborrow.ac
lake exe accord --heap-limit 1 Tests/fixtures/return-activation.ac
lake exe accord --heap-limit 1 Tests/fixtures/iter-control.ac
lake exe accord --heap-limit 0 Tests/fixtures/iter-control.ac
```

[回归](../../../Tests/FrameSound.lean)随默认构建运行，含端口交出和接回、重复占位、结果覆盖共享名、等长异型返回列，以及仅改变嵌套捕获目标的来源反例、部分应用后成功执行与除零失败。公理检查应只列出 `propext`、`Classical.choice`、`Quot.sound` 的子集。`CheckProjection` 报告受检过程数、有资源名字交接的过程数、空帧入口数，以及含共享形参、返回资源的过程数。每份程序中的过程分别计数。`CheckFrames` 需要 Clang，核对跨层转借的结果和两次分配、两次释放。四个解释结果依次为 42、42、42、−1。

### 从空环境重放

默认构建完成后可用 `lake env leanchecker --fresh Accord.Proof.Soundness` 让 Lean 内核从空环境重放整个模块和导入的声明。若只复核顶层定理和它用到的声明，可以单独导出并交给两个检查器。

```sh
lake env leanexport Accord.Proof.Soundness -- Accord.Run.Safety.runSource_sound > .lake/build/runSource_sound.jsonl
lake env leanchecker-paranoid --from-export .lake/build/runSource_sound.jsonl
lake env lean4lean --import .lake/build/runSource_sound.jsonl
```

`lean4lean` 使用 `--import` 读取导出的 JSON 行文件，避开不同构建之间的 `.olean` 文件头差异。本次复核通过了 17,505 条声明，导出文件约 200 MiB。复查完成后可以删除。这里检查的是定理及其依赖的证明项，仍需对照上面的验证边界理解定理的含义。
