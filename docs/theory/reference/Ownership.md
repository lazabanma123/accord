# 所有权与世代

[Lean 工程](../README.md) · [查定理](../Guide.md) · [复核记录](Verification.md)

## 为什么要记录出口

从空表开始，单独执行 `C a` 合法。连续执行两次，第二次会覆盖还活着的实例。仅凭两段都通过 `check` 推不出组合安全。[Owner](../../../Tests/Owner.lean) 中的 `prefix_not_closed` 证明了这个反例。

把能够从资源表 I 走到 O 的片段记为 E(I, O)。表记录哪些槽位已占用、每个有效别名指向哪个槽位。顺序组合采用列表连接。

$$
A \mathbin{+\!+} B \in E(I,O)
\iff
\exists M,\quad A\in E(I,M)\land B\in E(M,O).
$$

[Composition.lean](../../../SHITalgebra/Core/Base/Composition.lean) 中的 `fragment_append_iff` 证明了两个方向。取入口、出口都为空的集合，得到 `closed_append`，其中任意两段都能串接。`closed_sound` 还保证闭合程序从空堆开始执行成功，结束时每个槽位都为空。对任意固定表 I，`repeat_fragment` 证明 E(I, I) 中的片段可以重复任意有限次。这里没有假设具体堆在每轮结束后恢复原值。

## 为什么表里可以省掉世代号

[Model.lean](../../../SHITalgebra/Core/Base/Model.lean) 区分槽位和实例。创建向空槽位写入初值。绑定把当前实例交给一个别名，也能经别名再次绑定。读、写、释放可以经槽位或别名执行。这个模型暂时只判断目标存活性。

| 执行步骤 | 参考堆 | 检查器 |
| --- | --- | --- |
| 在槽 a 创建，绑定 p | p 记录 (a, 0) | p 指向 a |
| 释放 a | a 的世代推进到 1，p 保留原记录 | 撤销所有指向 a 的别名 |
| 在 a 重新创建 | p 的世代已过期 | a 已占用，p 仍无绑定 |
| 经 p 读取 | 失败 | 拒绝 |

[Soundness.lean](../../../SHITalgebra/Core/Base/Soundness.lean) 中的 `NoFuture` 要求别名不能预先指向未来世代。从空堆开始，每个成功步骤都保持这条性质。由此 `invalidate` 证明释放时两种处理等价，`simulation` 将对应关系推广到任意有限指令序列，`check_iff_runs` 证明从空状态起检查通过当且仅当参考执行成功。通过 `check` 允许留下活资源，清空责任由 `Closed` 另行表达。

[SlotHistory.lean](../../../SHITalgebra/Derived/Owner/SlotHistory.lean) 的 `observe_eval` 说明，只用整槽所有者指令时，相同的入口绑定、槽数据和累加器决定执行成败及这三项出口结果。参考世代和旧别名表可以不同。若允许通过旧别名访问，两个同槽同值的入口就能得出不同的读取结果。见 [HistoryTests](../../../Tests/Observation.lean)。

[调用返回扫描](../../../Accord/Proof/ReturnSlots.lean)固定名字、端口和腾空集合，[任务启动与等待](../../../Accord/Proof/TaskBridge.lean)固定槽数据和帧内其余信息，[通道回放](../../../SHITalgebra/Core/E/DepChannel.lean)固定已生成的指令。各自的等价性只比较这些条件下的结果，不比较不同的调度或日志。

[SlotCycle.lean](../../../SHITalgebra/Derived/Base/SlotCycle.lean) 比较先创建再释放和先释放再原样重建。两者都恢复所有者表并推进一次槽位世代。在 `NoFuture` 下，资源投影恢复当且仅当入口没有能解析到该槽的别名。可达空槽的后续行为和反例见 [SlotCycleTests](../../../Tests/Observation.lean)。

若只允许整槽所有者指令，[Observation.lean](../../../SHITalgebra/Derived/Owner/Observation.lean) 中的 `path_iff` 将检查等价地描述为所有者部分单射的扩张、收缩、置换与有条件的原样保持。`env_iff` 证明在 `OwnOK` 下，映射相等当且仅当所有有限名字指令后缀的成败相同。长度至多为 2 的区分用例已经足够。

[Action](../../../SHITalgebra/Derived/Algebra/Action.lean) 把有限指令对合法所有者映射的作用组成带零幺半群。`denote_eq_iff` 将两段程序的相等性归结为在任意合法入口上比较短后缀的成败。[通用幂等引理](../../../SHITalgebra/Derived/Algebra/Identities.lean) 同时用于 Move 往返和先释放再创建。此目标不改变检查器或解释器。

[纯共享借用](../../../SHITalgebra/Derived/Algebra/Shared.lean) 在词法别名环境下把整个块表示为同一个幺半群中的元素。`encode_lower` 核对原有编译路径的拒绝、出口和槽位指令。`no_shared_wrapper` 说明只保留块体的所有者作用会过早丢失读写差异。

[混合借用](../../../SHITalgebra/Derived/Algebra/Borrow.lean) 允许整槽 Shared 和 Excl 任意有限嵌套。`block_action` 共用入口检查，`block_prefix` 核对授权后每个前缀的根绑定与世代。`early_zero` 排除了先移走临时名再试图修补的路径。纯共享证明通过 `encode_eq_represent` 复用这一实现。

[固定依赖](../../../SHITalgebra/Derived/Algebra/Dependency.lean) 在所有者单步后检查子槽存活是否蕴含父槽存活。`no_postfilter` 给出不能推迟到出口的反例。[scan_eq_iff](../../../SHITalgebra/Core/E/Dep.lean) 刻画哪些固定边表对全部扫描等价，不改变实际分配来源。

[动态依赖与槽位复用](../../../SHITalgebra/Derived/Algebra/Reuse.lean) 的 `after_free` 比较释放后的任意有限后缀。`rebuilt` 说明只看入口与出口不能判断实例连续性。[stays_iff_epoch](../../../SHITalgebra/Core/E/DepRenew.lean) 将参考堆的世代相等转成活槽在每一步都保持存活。

[动态依赖汇合](../../../SHITalgebra/Derived/Algebra/Join.lean) 统一调用返回和普通分支的合并规则。无循环时，合并后检查一次恰好等价于两侧分别通过。有循环时，`join_forward` 证明两侧都通过足以推出合并后通过，[JoinTests.loop_counterexample](../../../SHITalgebra/Examples/Join.lean) 展示逆向不成立。

[循环入口实验](../../../SHITalgebra/Derived/Algebra/Loop.lean) 用[集合乘积](../../../SHITalgebra/Derived/Algebra/Obligations.lean) 表示依赖与分配资格。分支汇合取最小上界，循环入口同时覆盖零轮和回边。`tryLoop_least` 和 `tryLoop_safe` 证明实验成功时摘要最小且满足现有执行安全性质。[nested_miss](../../../SHITalgebra/Examples/Loop.lean) 给出嵌套循环的漏判。现有检查器仍采用严格平衡。

[嵌套循环实验](../../../SHITalgebra/Derived/Algebra/Nested.lean) 在验证内层后只保留依赖摘要。`Nested.verified` 证明成功时的执行安全，`Nested.preserves` 保留正式检查器原有出口，`Nested.nest_same` 覆盖任意层直接嵌套。[重绑定证明](../../../SHITalgebra/Derived/Algebra/Rebind.lean) 允许只含读、写和移动的循环直接沿用外层当前的合法依赖表，所有者帧保持一致。对含创建或释放的循环，[新增依赖证明](../../../SHITalgebra/Derived/Algebra/ExtraLinks.lean) 要求子实例连续时父实例也连续。[释放顺序](../../../SHITalgebra/Derived/Algebra/ReleaseOrder.lean) 允许先释放子实例再重建父槽，并证明已有调度器生成的清理块满足全部入口依赖。[依赖覆盖证明](../../../SHITalgebra/Derived/Algebra/Coverage.lean) 将清理和循环回放的顺序要求统一为 D ⊆ G。回放等价式要求依赖无自环，分配资格另行检查。

[释放摘要代数](../../../SHITalgebra/Derived/Algebra/ReleaseAlgebra.lean) 将释放顺序 G 和必经释放集合 M 组成可顺序组合的摘要。分支取交，循环与空段取交。仅保留 G 会漏掉[零轮后接释放的反例](../../../SHITalgebra/Examples/ReleaseAlgebra.lean)。

[跨槽依赖](../../../SHITalgebra/Derived/Algebra/Coverage.lean) 的顺序与前缀证明复用[串行契约](../../../SHITalgebra/Core/Owner/Preserves.lean)。一条旧边可保留、解除或导致拒绝。`wp_profile` 证明正向执行与反推入口条件一致。

[词法借用契约](../../../SHITalgebra/Derived/Algebra/BorrowContract.lean) 与[整槽退出](../../../SHITalgebra/Derived/Algebra/ScopeExit.lean) 共用串行步骤。退出投影到局部名为空的合法状态。将返回交接移到清理之后时，清理名单随名字置换，且保留原入口的目标空闲检查。可对照[借用契约](../../../SHITalgebra/Examples/BorrowContract.lean)与[退出顺序反例](../../../SHITalgebra/Examples/ScopeExit.lean)。

[带槽所有权变换](../../../SHITalgebra/Derived/Algebra/Inverse.lean) 在每次释放时从当前绑定补入槽号。固定标注的有限程序在所有者映射上构成带零逆幺半群。普通释放可对应多个不同标注，反向执行也无法找回旧载荷。

[借用块的逆](../../../SHITalgebra/Derived/Algebra/BorrowInverse.lean) 保留词法权限、块边界和写权限要求。对已按内层权限检查的块体，根绑定与临时名保持不变，入口测试与块体交换。反向代表恢复所有者映射。

[带父槽的释放](../../../SHITalgebra/Derived/Algebra/ParentInverse.lean) 按现有平衡关系刻画 F 丢掉的槽号、父槽集合和分配资格。汇合后若有多个候选父槽，一次创建无法重建该摘要。

[结构化检查等价](../../../SHITalgebra/Derived/Algebra/CheckEquivalence.lean) 证明相同的资源判决与出口摘要可以逐层用于顺序、分支和循环。移动共同后段需要区分帧对齐和回边检查，[两个方向各有反例](../../../SHITalgebra/Examples/CheckEquivalence.lean)。

[并发和授权的检查等价](../../../SHITalgebra/Derived/Algebra/ParallelAdmission.lean) 用访问与写入集合刻画有限整槽读写臂之间的冲突。各自通过调度核对后复用 SameCheck。E 外层按组装成败和请求集合比较任意宿主的判决。

[Observation.lean](../../../SHITalgebra/Derived/Owner/Observation.lean) 证明在 `NoFuture` 且有效别名只指向活槽时，所有有限槽位后缀的接受结果恰好刻画资源投影。对于满足 `OwnOK` 和 `LiveRefs` 的整槽 Frame，分别观察槽位指令和所有者指令，长度至多为 2 的测试已能区分不同的所有者映射或别名映射。假设与单步反例见 [ObservationTests](../../../Tests/Observation.lean)。

### 复用槽位不会恢复旧别名

[Revocation.lean](../../../SHITalgebra/Derived/Base/Revocation.lean) 从一次成功的 F 开始。若当时别名 x 指向被释放的槽，那么无论经槽还是经其他别名释放，x 都会失效。此后只要没有以 x 为目标的新绑定，任意有限段成功执行都保持 x 无绑定（`stays_absent`、`revoked`）。中间可以反复创建、释放同一槽，也可以绑定其他名字。`reject` 和 `heap_reject` 证明随后经 x 读取、写入、释放或绑定别名都会失败。`rebind` 要求新来源可用，允许目标名字复用。失效的 x 无法以自己为来源恢复。

例中 9 绑定到槽 34，10 经 9 绑定到同一槽。经 10 释放后，两者一起失效。槽 34 反复写入相同初值 7，别名 9 仍不可读。重新绑定 9 到当前的 34 后读到 7，改经别名 11 绑定到槽 45 则读到 99。两种情况下 10 都保持失效。

`same_future` 证明两个满足 `NoFuture` 的参考堆若投影相同，接上同一有限指令串后，要么都失败，要么都成功且出口投影仍相同。载荷、累加器和世代无需相等。反例 `futureRef` 人为让别名提前指向第 1 代。第 0 代时它看似无效，释放并重建后却能读取新值。正常执行从空堆出发不会产生这种记录。

这组结论限于给定的 `Op` 序列和通过表解析的别名。未证明不同载荷一定选择同一控制流，也不涵盖绕过别名表直接传给分配器的旧句柄。

## 所有权转移

[Owner.lean](../../../SHITalgebra/Core/Owner/Owner.lean) 的 `OwnOK.reindex` 证明任意名字双射保持整槽所有权。反向交换恢复原映射的 `transfer_back` 供 L1 和借用证明共用。`relay_move` 则直接判断经中转名连续移动两次能否成功，覆盖归还与通道载荷转交。两条指令之间有其他操作时，还须另证相关绑定与权限的保持条件。

[名字置换](../../../SHITalgebra/Derived/Owner/NamePermutation.lean)证明，在满足 `OwnOK` 的有限整槽所有者表之间，活槽集合相同等价于可以通过合法 Move 重排所有者。给定覆盖两端名字的有限名单，额外提供一个空名字就足够。`Via.full` 说明若允许名单中的名字全被占用，合法的 Move 序列只能保持原表。

底层的 `bind` 增加一个别名，原来的访问路径仍然可用。[Owner.lean](../../../SHITalgebra/Core/Owner/Owner.lean) 在槽位之上另设所有者环境 Γ。创建时指定候选槽位，读、写、移动、释放只能使用名字。解析器检查名字是否可用，底层检查槽位是否可用。`OwnOK` 要求每个活槽恰有一个所有者，空槽没有所有者。检查器直接查询 `live`，无需枚举所有名字。

当且仅当 x 已绑定且 y 未绑定，`move x y` 才能通过解析。此时交换两个名字的绑定，恰好让 x 失效、y 接管原槽。`move_spec` 证明其余名字不变且 `OwnOK` 仍成立。`move_unchanged` 证明这一步生成空指令序列，底层表和堆保持原样。

| 名字层指令 | 底层指令 | 执行后的所有者 | 槽 9 的值与世代 |
| --- | --- | --- | --- |
| `create x 9 7` | `create 9 7` | x | 7，0 |
| `move x y` | 无 | y | 7，0 |
| `read y` | `read 9` | y | 7，0 |
| `free y` | `free 9` | 无 | 空，1 |

紧接移动后，读、写、释放或再次移出 x 都被拒绝。此时可以用 x 在空槽 8 创建新值。若改用槽 9，名字检查通过，槽位检查拒绝，因为 y 仍持有它。

[OwnerSoundness.lean](../../../SHITalgebra/Core/Owner/OwnerSoundness.lean) 中的 `lower_preserves` 将唯一所有权推广到整段成功的直线程序。`Owner.check_sound` 证明从空状态通过检查的程序能在参考堆上执行成功，出口保持 `OwnOK` 与 `NoFuture`。检查与执行共用名字解析器，尚未证明独立源语言到该模型的翻译正确性。
