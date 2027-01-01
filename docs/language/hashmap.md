# 哈希表与集合

导入 [std.collections.hashmap](../../stdlib/collections/hashmap.ac) 使用 `HashMap(K, V)`，导入 [std.collections.set](../../stdlib/collections/set.ac) 使用 `Set(K)`。下例输出 42。

```accord
import std.collections.hashmap;

fn lookup = () -> Result(i32, AllocError) {
    let scores = HashMap.try_new(i32, i32, 4).try!();
    let added = hashmap.try_insert(scores, 7, 42).try!();
    let value = hashmap.get(scores, 7);
    match value {
        Some(n) => { return Ok(n); }
        None => { return Ok(0); }
    }
}

fn main = () -> i32 {
    let result = lookup();
    match result { Ok(n) => { return n; } Err(_) => { return -1; } }
}
```

## 选择键和值

键须实现 `Copy`、[Eq](../../stdlib/core/eq.ac) 和 [Hash](../../stdlib/core/hash.ac)，值须实现 `Copy`。键和值还须分别满足 [Vec](../../stdlib/collections/vec.ac) 的元素布局限制。当前可用的组合包括整数、布尔值和由标量组成的非空 `Copy` 结构。整数和 `Bool` 自带比较与哈希实现。用户结构可参考[冲突测试](../../Tests/fixtures/hashmap85.ac)里的 `Label` 和 `Score`。

`equal` 须定义等价关系，相等的键必须有相同的 `hash`，且键在表内时比较和哈希结果须保持稳定。编译器检查接口的可用性，这些语义条件由实现者保证。整数哈希取转换为 `usize` 的低位，布尔哈希为 0 或 1。不同键可以具有相同的哈希值。

## 操作

| 操作 | 结果 |
| --- | --- |
| `HashMap.try_new(K, V, n)`、`Set.try_new(K, n)` | 构造容量为 n 的容器，返回 `Result`。零容量返回 `Err(InvalidLayout)`。 |
| `hashmap.len(m)`、`set.len(s)` | 当前键数。 |
| `hashmap.capacity(m)`、`set.capacity(s)` | 无需扩容时能容纳的键总数。 |
| `hashmap.try_insert(m, key, value)` | 新增返回 `Ok(true)`。已有等价键时保留原键，覆写值并返回 `Ok(false)`。 |
| `hashmap.get(m, key)`、`hashmap.remove(m, key)` | 返回 `Option(V)`。前者只读，后者移除并返回旧值。 |
| `m.lookup(key)`、`m.get_mut(key)` | 通过 `Option(ref V)` 借读或 `Option(mut V)` 独占值。未命中时返回 `None`。 |
| `set.try_insert(s, key)` | 新增返回 `Ok(true)`，重复返回 `Ok(false)`。 |
| `set.contains(s, key)`、`set.remove(s, key)` | 分别报告是否存在、是否移除了该键，均返回 `Bool`。 |
| `hashmap.try_reserve(m, n)`、`set.try_reserve(s, n)` | 容量至少增至 n，返回实际容量 `Ok(capacity)`。已足够时保持原容量。 |

满表插入新键时容量翻倍。扩容会临时同时保有新旧两张表，迁移和插入成功后才替换旧表。请求的容量无法按元素布局表示时返回 `Err(InvalidLayout)`，分配失败或翻倍溢出时返回 `Err(OutOfMemory)`。扩容返回 `Err` 时原表保留原内容与容量。删除后桶可复用，已删除的键值字节可能留在缓冲区内，直到复用或释放。

[单源借用](README.md#单源借用出口)从第一个参数 `m` 借出，查找用的 `key` 在调用结束后可以继续修改。命中的 `mut` 分支中只能通过借出的名字修改值。未命中时可以直接插入同一张表，见[可运行示例](../../Tests/fixtures/loan-hashmap.ac)。这两种访问方式沿用现有键和值的类型限制。

## 成本与限制

按固定大小的元素、常数时间的哈希与相等比较，以及每次 `Vec` 下标访问为常数计，长度与容量查询为常数时间。这里统计的是容器操作，不含解释器的执行开销。容量为 m 的表采用线性探测，一次查找、删除或不扩容插入最多探测 m 个桶。大量碰撞、满表或大量删除标记都可能导致线性扫描。含 n 个键的表扩至 M 个桶时，初始化与扫描成本为 O(M + m)，重新插入最坏另需 O(n²)。集合复用 `HashMap(K, Bool)`。当前版本不自动缩容，也不提供元素迭代器或 Move 载荷。

## 复现

在仓库根目录构建后运行下列命令。前三条的预期输出依次为 `42`、`43`、`42`。原生运行需要 [Clang 环境](../../README.md#用-clang-运行)。

```sh
lake exe accord Tests/fixtures/hashmap85.ac
lake exe accord --heap-limit 4 Tests/fixtures/hashmap85.ac
lake exe accord --native Tests/fixtures/hashmap85.ac
lake env lean --run Tests/Checks/CheckHashMap.lean
```

[样例](../../Tests/fixtures/hashmap85.ac)用相同哈希值的不同键检查跨表尾探测、删后重查和等价键覆写。配额 4 时扩容申请第二个缓冲区失败，程序确认原有四项、容量和长度未变，且新键没有插入，才返回 `43`。[专项测试](../../Tests/Checks/CheckHashMap.lean)还核对解释器各档配额下的创建与释放次数，以及缺少接口实现、用 Move 值作载荷和外部访问私有字段等拒绝路径。
