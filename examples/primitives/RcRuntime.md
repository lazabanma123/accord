# RcRuntime 能从父子依赖中获得什么

[双池程序](rc-runtime.ac)用 `left.new 32` 和 `right.new 32` 构造两份等值载荷。每个 Runtime 同时管理一个对象，发出的每张凭证独占自己 Arena 的四个字节。Runtime 独占堆上的载荷，最后一次显式归还把 `rt.data` 改为 `None`。Arena 在退出时批量回收存储，单张凭证退出不回退游标。

这里的 `Rc T` 是实验自己定义的结构，只实现了 i32。点调用用 [std.lang.oop](../../stdlib/lang/oop.ac) 展开，`new` 返回 `Result (Rc i32) AllocError`。示例没有导入 [std.runtime.rc](../../stdlib/runtime/rc.ac)，也没有使用外部函数或新增原语。实验复用现有 Arena 与 Owned 的存储支持。每张凭证需要额外的分配空间，与标准库 Rc 的成本不同。

## 复现

在仓库根目录运行。

```sh
lake build accord
lake exe accord --trace examples/primitives/rc-runtime.ac
lake exe accord --trust examples/primitives/rc-runtime.ac
lake env lean --run examples/primitives/RuntimeChecks.lean
```

[运行脚本](RuntimeChecks.lean)使用同一份 Runtime 定义，把[对照程序](rc-runtime-cases.ac.inc)的不同入口交给 CLI。脚本比较退出码、返回值、诊断、Release 读到的标签和凭证释放次数。表中保留了计数未归零、跨池误读等错误结果，便于对照检查器能发现哪些问题。

| 用例 | 观察 | 含义 |
| --- | --- | --- |
| two | 返回 32，三张凭证清理时读到 11、11、22 | 原凭证先归还，副本跨函数返回。右池拒绝读取和接收左池凭证并把它交还，左池清空后右池仍能读取 |
| scoped | 返回 42，计数归零，载荷为空 | 回调提前返回后，外层函数仍能归还凭证。回调只收到整数 |
| exhausted | 返回 0 | Arena 只能容纳一张凭证时，申请副本失败，原凭证仍由 keep 归还 |
| stale_count | 返回 1 | 提前返回时自动 Release 已释放凭证，父对象仍记录一份强引用 |
| plain_clone | 返回 -1 | 默认 clone 复制了凭证，没经过 share。归还原件后，副本读到 None |
| same_tag | 返回 99 | 两池共用标签 11，左池的凭证读到了右池的 99。调用者给的整数无法保证实例唯一 |
| joined_no_replace | 返回 11 | 经过 choose 选中左池，两个池都保留时可继续使用 |
| direct | 返回 11 | 直接从左池创建凭证，仍可替换右池的 Arena |
| joined | ARENA_ESCAPE | 把 direct 的创建改成 `choose true left right` 后，同一处右池替换被拒绝 |
| replace_parent | ARENA_ESCAPE | 替换实际提供凭证的左池 Arena 被拒绝 |
| escape | ARENA_ESCAPE | 不能把凭证单独带出局部 Runtime |

双池程序的 `--trust` 只要求 `Alloc`，外部信任列表为空。轨迹中三个 `Depend` 的父槽依次为 1、2、1。三次 `F token`、两次 `F #old` 后才清理两份 Arena 后备存储。用 `lake exe accord --native examples/primitives/rc-runtime.ac` 运行双池程序，应返回 32。[原生回归](../../Tests/Checks/CheckC11.lean)核对该入口的七次分配与七次释放。表中的 11 项对照由解释器运行。

## 存储依赖与归还权限

**谁必须保持存活？** [Allocation](../../Accord/IR/Allocation.lean) 对分支依赖取并集，跨调用传递可能的父槽，再检查释放顺序。direct 和 joined 展示了当前摘要丢失的一点精度。joined 中的实参是常量，实际父对象仍是左池。保守拒绝这一写法没有证明表达力缺失。

**归还时应该改谁？** 凭证的存储父槽指向 Arena 的后备存储。计数和载荷是 Runtime 中的另两个字段。[ReleasePlan](../../Accord/Frontend/Parser.lean) 和 [releaseCode](../../Accord/IR/Lower.lean) 只为清理传入自身字段。即使存储父槽唯一，也没有由此获得写入计数的权限。把所有候选父对象都减一次会损坏其他实例。

**怎样验证归还目标？** [作用域归还实验](ScopedReturn.lean)对照[手写和自动生成的归还调用](rc-scoped.ac.inc)。单一来源时直接调用 `give_back`。两个来源在分支后汇合时，选择函数用普通枚举记录返回点，调用者只向选中的池归还一次。实验脚本单独改写语法树，直接运行原始 CLI 仍可复现上表的反例。

**归还一次能保证计数正确吗？** [归还测试](ReleaseChecks.lean)比较显式调用与清理点自动补齐的调用，并覆盖[拒收时取回凭证](rc-release.ac.inc)的路径。拒收时 `Some back` 仍携带原凭证。若只删除 `give_back` 里的减计数语句，目标正确、调用一次、凭证释放一次，池内计数仍是 1。复制凭证时也必须另行保证增持。实验只覆盖能确定接收者并取得写回权限的路径，未证明通用计数守恒。

在仓库根目录分别运行两个实验。

```sh
lake env lean --run examples/primitives/ScopedReturn.lean
lake env lean --run examples/primitives/ReleaseChecks.lean
```
