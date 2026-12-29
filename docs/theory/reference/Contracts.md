# 附加契约与分配器示例

在仓库根目录运行 `lake build` 即可复核本页全部证明和测试。使用这些结论时需要逐项满足各自的前提。普通调用仍可替换资源，顺序调用也可读取前一次写入的结果。

普通整槽检查允许把新实例交回同一个名字。要保证原实例仍在，或限制哪些槽可以写入，还需要额外的调用契约。[ReturnIdentity](../../../SHITalgebra/Derived/Call/ReturnIdentity.lean) 对照普通整槽检查、原实例归还和可写集合。

## 同根独占转借共用一个单元

[Reborrow.lean](../../../SHITalgebra/Derived/Borrow/Reborrow.lean) 允许在同一个私有 `u32` 的独占借用内顺序执行多段计算，也可以将当前持有者独占转借给新名字。嵌套深度任意有限。每段以当前持有者为左值，右侧加数仍按[权限和槽身份](Storage.md#按权限和槽身份选择加数)解析。

检查器进入子块时调用 `Borrow.enter`，处理后续语句时重新使用父环境。`same_slot` 证明新持有者仍指向同一槽。`lexical` 证明子块内暂停父名，退出后子名不可见。即使子块为空，也不能用一个仍在使用的名字建立转借。

参考执行为每段单独解析目的槽。`uniform` 证明这些槽全部相同，因此目标只保留一个槽号和一串操作。`thread_cell` 证明两段串接时传递当前值和最后读数，发生溢出就停止。`compiled` 将单次 `withCell` 与逐段按槽访问的参考堆执行联系起来，保持活槽内容、最后读数和溢出结果。

[ReborrowTests](../../../Tests/Reborrow.lean) 的根槽初值为 34，另一槽为 8。外层写入 42，内层翻倍，退出后外层读取，最终结果为 `(84,84,8)`。三项依次是外层借用名的读数、归还后根槽的值和另一槽的值。若内层从入口的 34 重新开始，就会算出 68。另一个反例将 2147483648 传给内层翻倍，后续置零不能掩盖溢出。

这里的一次建单元和一次写回描述模型的执行语义。块内没有创建、释放、移动、跨根写入或共享转借。尚未验证 C11 生成器或实际机器的存储开销。

在仓库根目录构建后，用 PowerShell 复核原定理与反例。

```powershell
@'
import Tests.Reborrow
open SHITalgebra
#print axioms Reborrow.same_slot
#print axioms Reborrow.lexical
#print axioms Reborrow.uniform
#print axioms Reborrow.thread_cell
#print axioms Reborrow.simulation
#print axioms Reborrow.compiled
#eval [ReborrowTests.demo,ReborrowTests.siblings,ReborrowTests.deep].map ReborrowTests.result
#eval [2147483647,2147483648].map fun n => ReborrowTests.result (ReborrowTests.boundary n)
#eval ReborrowTests.result (.loan 1 (.chunk [.add 7]))
'@ | lake env lean --stdin
```

## 多个独占输出与计算失败

[MultiCall.lean](../../../SHITalgebra/Derived/Call/MultiCall.lean) 把任意有限个已验证的只读标量计算放在一起。每项有一个已初始化的独占目标。模型先按顺序算出全部结果，全部成功才开始写入。若某项溢出，停止后续计算，丢弃已经算出的标量。它们没有清理责任。

单项检查还不够。例如，第一项写 a，第二项读 a 写 b。两项各自都能通过，合在一起就有读写重叠。`prepare` 先复用 `MixedCall.direct` 核对权限，随后按槽检查所有目标互异，并排除任一目标与任一输入重叠。不同输入仍可以读取同一个槽。`prepared` 和 `disjoint` 保证顺序与分离条件。

| 计算 | 旧值 | n = 3 | n = 2147483648 |
| --- | --- | --- | --- |
| 第一项写入 21 + 21 | 70 | 42 | 70 |
| 第二项写入 21 + 5 | 80 | 26 | 80 |
| 第三项写入 n + n | 90 | 6 | 90，报告 u32 溢出 |

`staged` 证明依次执行每项共享计算，只改变读结果寄存器，结果与从入口堆求值一致。`unchanged_on_overflow` 保证出错时保留全部数据、世代和别名。`targets` 证明成功时结果逐一对应输出槽。`store_sound` 和 `store_prefix` 证明逐条写入可以执行，任意前缀都保留资源表及尚未写入的槽。`written` 验证所有目标的结果和所有输入的原值。`sound` 与 `caller_sound` 保证两种出口都能接同一份通过授权的后续代码。

[MultiCallTests](../../../Tests/MultiCall.lean) 包含空列表、单项、两项和三项，首项、中间项和末项溢出，交叉读写冲突，独占转借，内层循环与后续清理。该结论限于串行执行、独立整槽和无清理责任的标量。写入逐条发生，不提供并发原子性。若暂存的结果本身拥有资源，失败时还需要清理已构造的部分。

在仓库根目录运行 `lake build` 后，用 PowerShell 核对旧值保留和跨项冲突。

```powershell
@'
import Tests.MultiCall
open SHITalgebra
#print axioms Owner.MultiCall.prepared
#print axioms Owner.MultiCall.disjoint
#print axioms Owner.MultiCall.staged
#print axioms Owner.MultiCall.targets
#print axioms Owner.MultiCall.store_sound
#print axioms Owner.MultiCall.unchanged_on_overflow
#print axioms Owner.MultiCall.store_prefix
#print axioms Owner.MultiCall.written
#print axioms Owner.MultiCall.sound
#print axioms Owner.MultiCall.caller_sound
#eval MultiCallTests.observe MultiCallTests.triple 3
#eval MultiCallTests.observe MultiCallTests.triple 2147483648
#eval [MultiCallTests.accepted [MultiCallTests.first],MultiCallTests.accepted [MultiCallTests.add 20 10 1],MultiCallTests.accepted [MultiCallTests.first,MultiCallTests.add 20 10 1]]
'@ | lake env lean --stdin
```

## 普通调用与递归调用共用原实例归还契约

[SameReturn.lean](../../../SHITalgebra/Derived/Call/SameReturn.lean) 的 `Returned` 描述一个独占整槽正常归还后的保证。调用者恢复原名字表，堆投影与入口一致，参数的槽和世代保持不变，内容可变。其他入口活槽的名字、世代和内容保持不变。局部临时槽可在函数内创建和清理，所以空槽的世代可以推进。

| 阶段 | 普通调用 | 递归调用 |
| --- | --- | --- |
| 定义检查 | 在 `Summary.compile` 上追加布局与全部路径的身份检查，参数只在形参名和返回名之间转移 | `RecursiveArg.checkGroup` 检查整组，局部槽与参数分离 |
| 调用点 | `link (.fixed x q)` 另核对形参号、布局匹配和布局名字的借用状态 | `link .isolated` 使用独立帧，无需占用调用者临时名 |
| 提供归还证明 | `direct` 在实际路径末尾把返回名移回形参名 | `recursive` 只接受真正返回的结果，暂停的栈不能提供归还证明 |

两条路径都通过 `RecursiveCall.prepare` 核对参数独占权限和保留资源的依赖。调用点的 `link` 只检查适配性，使用定理时须提供相应的定义检查结果。`Returned.continueWith` 在两种调用后都能复用原表检查后续直线代码。`Returned.compose` 证明对同一实参的连续调用仍满足该契约。

[SameReturnTests](../../../Tests/SameReturn.lean) 中两段普通调用都以名字 20、槽 3、值 99 返回。第一段保留第 1 代，另一段只在正常退出路径释放后原槽重建，世代变为 2。后者通过一般摘要检查，但不能获得原实例归还契约。组合测例再让递归组把同一参数改为 42，保留字段仍为 17、18。

当前只统一单个独占整槽的归还保证。普通调用的临时名字与调用者共用布局，检查会保守拒绝经第三个名字转交的写法。该契约没有证明整个调用在数值结果、其他副作用或终止行为上等价于一条写指令。

## 顺序调用的可写集合

[WriteSet.lean](../../../SHITalgebra/Derived/Call/WriteSet.lean) 把每次调用允许修改的实参解析成入口槽号。对同一张资源表和借用表上检查通过的两段调用，`union` 证明

$$
W(A \mathbin{+\!+} B) = W(A) \cup W(B).
$$

这里按成员关系比较集合。`writes` 对槽号去重，空序列得到空集。任一调用不满足权限或依赖条件时，整段检查失败。`run` 是按原顺序执行的参考语义，安全定理同时要求 `writes` 成功。去重只适用于摘要。

* `sound` 从每次调用的原实例归还证明推得整段正常返回时，每个入口活槽都保留世代，集合外的活槽还保留内容。`Bound.changed` 因此保证有净变化的入口活槽属于可写集合。
* `prefix_bound` 将上述保证推广到已经返回的调用前缀。递归未返回时不能用它的结果继续执行。`Bound.continueWith` 让后续直线代码沿用入口表。

[WriteSetTests](../../../Tests/WriteSet.lean) 将普通调用和递归调用分别作用于槽 3 和 1，验证槽 2 与分配祖先不变。另一个例子先写 99 再写 23，恰好恢复槽 3 的初值。倒序执行后得到 99。两种顺序都得到可写集合 $\{3\}$。集合描述调用者活资源的修改权限，不能据此推断实际写入次数、交换调用顺序或判断一般副作用。

在仓库根目录运行 `lake build` 后，用 PowerShell 核对两个模块的定理和反例。

```powershell
@'
import Tests.WriteSet
open SHITalgebra
#print axioms Owner.SameReturn.compiled
#print axioms Owner.SameReturn.direct
#print axioms Owner.SameReturn.recursive
#print axioms Owner.SameReturn.Returned.other
#print axioms Owner.SameReturn.Returned.continueWith
#print axioms Owner.SameReturn.Returned.compose
#print axioms Owner.SameReturn.continueFrom
#print axioms Owner.WriteSet.union
#print axioms Owner.WriteSet.live
#print axioms Owner.WriteSet.single
#print axioms Owner.WriteSet.Bound.compose
#print axioms Owner.WriteSet.sound
#print axioms Owner.WriteSet.Bound.changed
#print axioms Owner.WriteSet.Bound.continueWith
#print axioms Owner.WriteSet.prefix_bound
#eval Owner.SameReturnTests.plain CallTests.sample
#eval Owner.SameReturnTests.plain Owner.SameReturnTests.replace
#eval Owner.SameReturnTests.chain .done
#eval Owner.SameReturnTests.chain (.round true [] .done)
#eval Owner.WriteSetTests.mixed
#eval Owner.WriteSetTests.repeatSlot
#eval Owner.WriteSetTests.checkFailures
'@ | lake env lean --stdin
```

## 长期资源与临时 Arena 分配

[ArenaScope.lean](../../../SHITalgebra/Examples/ArenaScope.lean) 允许循环入口已有活块和指向它们的别名。每轮可修改长期块的值、分配临时块、绑定临时别名。包装层按创建的逆序释放本轮新块，最后把游标退到入口位置。长期块上的写入持续可见。

- `Arena.Scope.check` 要求合法入口，拒绝块体中的显式释放和 Reset。出口的有序活槽清单必须与入口一致。每个绑定目标在入口和出口都须为空，既有别名可以用于读写。检查只枚举本轮实际绑定的名字。
- `checked` 和 `fragment` 证明回边恢复游标、活槽和别名表。`retained` 保证入口活块的存储位置和范围保持不变。证明据此排除了游标回退后仍有活块越过新边界的情况。
- `repeat_sound` 证明同一配置下，从具有相同检查状态的合法入口执行任意有限轮，均可重用这一轮的代码。`cycles` 是证明用的执行函数，调用前先检查块体。
- `prefix_sound` 保证每个指令前缀都保留长期槽的存活性和世代。`loop_sound` 给出整轮出口表。两者都要求入口参考堆满足 `NoFuture` 并投影到入口表，且证明了无世代执行器和参考堆投影相符。

模型限于固定的直线事件序列、整槽访问和作用域出口回退。临时块不含额外析构义务。任意游标回退、动态扩容和容器内部引用仍在范围之外。

有长期块时，0、1、5 轮后游标均为 8，槽 1 的值依次为 7、99、99，世代始终为 0，别名 9 仍可用。槽 2 每轮释放，世代依次为 0、1、5，别名 7 失效。整池清空后重建同名块得到 `some (8, [1], some 1, some 7, 1)`，最后一项暴露了世代变化。作用域检查拒绝这种替换，也拒绝复用槽 2 后直接读取旧别名。

在仓库根目录运行 `lake build` 后，用 PowerShell 复核[长期块与槽位复用测试](../../../Tests/ArenaScope.lean)。

```powershell
@'
import Tests.ArenaScope
open SHITalgebra
#print axioms Arena.Scope.retained
#print axioms Arena.Scope.checked
#print axioms Arena.Scope.fragment
#print axioms Arena.Scope.repeat_sound
#print axioms Arena.Scope.prefix_sound
#print axioms Arena.Scope.loop_sound
#eval [0, 1, 5].map ArenaScopeTests.observe
#eval ArenaScopeTests.replaced
#eval (ArenaScopeTests.compileBody ArenaScopeTests.replaceAll).isSome
#eval ArenaScopeTests.reuse.isSome
'@ | lake env lean --stdin
```
