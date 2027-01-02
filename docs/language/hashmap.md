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

键须实现 `Copy`、[Eq](../../stdlib/core/eq.ac) 和 [Hash](../../stdlib/core/hash.ac)。整数和 `Bool` 自带比较与哈希实现。自定义键可参考[冲突测试](../../Tests/fixtures/hashmap85.ac)里的 `Label`。

值沿用 [Vec](../../stdlib/collections/vec.ac) 的元素布局和清理限制。只有 `get` 要求值实现 `Copy`。例如 `HashMap(usize, Vec(i32))` 可按键借读或修改某一行，也可以把整行移出。带自定义 `Release` 的复合值仍不能封箱。

[可空值示例](../../Tests/fixtures/hashmap-option.ac)区分了缺失的键与存有 `None` 的键。对 `Option(Vec(i32))` 可以借读分支、移出整个值并重新插入。移出后立即连续解包并对内层向量调用 `pop`，仍可能因无法证明该资源列已激活而报 `RESOURCE_INACTIVE`。只需读取内容时，先用 `lookup` 在表内匹配。

`equal` 须定义等价关系，相等的键必须有相同的 `hash`，且键在表内时比较和哈希结果须保持稳定。编译器检查接口的可用性，这些语义条件由实现者保证。整数哈希取转换为 `usize` 的低位，布尔哈希为 0 或 1。不同键可以具有相同的哈希值。

## 操作

| 操作 | 结果 |
| --- | --- |
| `HashMap.try_new(K, V, n)`、`Set.try_new(K, n)` | 构造容量为 n 的容器，返回 `Result`。零容量返回 `Err(InvalidLayout)`。 |
| `hashmap.len(m)`、`set.len(s)` | 当前键数。 |
| `hashmap.capacity(m)`、`set.capacity(s)` | 无需扩容时能容纳的键总数。 |
| `hashmap.try_insert(m, key, value)` | 新增返回 `Ok(true)`。已有等价键时保留原键，覆写值并返回 `Ok(false)`。 |
| `hashmap.get(m, key)` | 返回 `Option(V)`，命中时复制值，仅适用于 `Copy`。 |
| `hashmap.remove(m, key)` | 返回 `Option(V)`，命中时把原值的所有权交给调用者，不分配。 |
| `m.lookup(key)`、`m.get_mut(key)` | 通过 `Option(ref V)` 借读或 `Option(mut V)` 独占值。未命中时返回 `None`。 |
| `m.value_at(i)`、`m.value_at_mut(i)` | 按当前值列的位置借读或独占，分别返回 `Option(ref V)` 和 `Option(mut V)`。位置越界返回 `None`。 |
| `set.try_insert(s, key)` | 新增返回 `Ok(true)`，重复返回 `Ok(false)`。 |
| `set.contains(s, key)`、`set.remove(s, key)` | 分别报告是否存在、是否移除了该键，均返回 `Bool`。 |
| `hashmap.try_reserve(m, n)`、`set.try_reserve(s, n)` | 容量至少增至 n，返回实际容量 `Ok(capacity)`。已足够时保持原容量。 |

插入会接管传入的 Move 值。覆写时保留原键，就地替换并清理旧值。插入新键可能需要为复合值封箱，即使表未满也可能分配失败。失败时本次传入的值随作用域清理，原有内容、长度与容量不变。

满表插入新键时容量翻倍。扩容先重建桶和键列，再整体迁移值列，现有元素保持行序，无需逐个复制或重新封箱。容量超出布局上限返回 `Err(InvalidLayout)`，分配失败或翻倍溢出返回 `Err(OutOfMemory)`。删除会在桶中留下可复用的墓碑，两列都用最后一项补位，并同步更新被移动的键所对应的桶。

[单源借用](README.md#单源借用出口)从第一个参数 `m` 借出，查找用的 `key` 在调用结束后可以继续修改。命中的 `mut` 分支中只能通过借出的名字修改值。未命中时可以直接插入同一张表，见[可运行示例](../../Tests/fixtures/loan-hashmap.ac)。[嵌套向量示例](../../Tests/fixtures/hashmap-move.ac)还展示了借改、删除和重新插入 Move 值。

## 按位置遍历值

需要逐个更新值时，在 `[0, m.len())` 内按位置借用。每轮结束自动归还，整轮遍历无须扫描空桶或逐键查表。下面的函数对每行追加一个数，发生分配错误时，之前已更新的行保留修改。

```accord
fn append_all = m: mut HashMap(usize, Vec(i32)) -> Result((), AllocError) {
    let i: usize = 0;
    while i < m.len() {
        let row: mut Vec(i32) = m.value_at_mut(i) else { return Err(InvalidLayout); };
        let n = row.try_push(1).try!();
        i = i + 1;
    }
    Ok(())
}
```

位置只在当前表中有意义。删除会让最后一个值补到空出的位置。需要跨修改追踪同一项时请保留键。借用期间不能删除或扩容，越界时没有借用留下。见[碰撞、移出和扩容后的遍历](../../Tests/fixtures/hashmap-move.ac)。

## 成本与限制

设表容量为 m，哈希和相等比较为常数时间，每个元素的存储布局固定，向量可常数时间访问下标。长度、容量和按位置借值的查询都是常数时间，遍历 n 个值需要 O(n) 次访问。查找和不扩容的插入最多探测 m 个桶。删除可能还要定位补位的键，最多探测两轮。大量碰撞、满表或大量墓碑都可能导致线性扫描。含 n 个键的表扩至 M 个桶时，初始化和迁移用 O(M + n)，重新建立索引最坏另需 O(n²)。这些成本不含解释器、分配器及释放旧值子树的开销。集合复用 `HashMap(K, Bool)`。当前版本不自动缩容，也不提供元素迭代器。

## 复现

在仓库根目录构建后运行下列命令。前三条的预期输出依次为 `42`、`43`、`42`。原生运行需要 [Clang 环境](../../README.md#用-clang-运行)。

```sh
lake exe accord Tests/fixtures/hashmap85.ac
lake exe accord --heap-limit 4 Tests/fixtures/hashmap85.ac
lake exe accord --native Tests/fixtures/hashmap85.ac
lake env lean --run Tests/Checks/CheckHashMap.lean
```

[样例](../../Tests/fixtures/hashmap85.ac)用相同哈希值的不同键检查跨表尾探测、删后重查和等价键覆写。配额 4 时扩容申请第二个缓冲区失败，程序确认原有四项、容量和长度未变，且新键没有插入，才返回 `43`。

[连续碰撞测试](../../Tests/fixtures/hashmap-collisions.ac)让 26 个键使用同一哈希值。删除一半、反序插入所有键并扩容后，逐项核对字段和独占资源。`lake env lean --run Tests/Checks/CheckC11.lean` 对照解释器和 Clang，核对结果为 `42`，创建与释放各 112 次。

[专项测试](../../Tests/Checks/CheckHashMap.lean)还检查独占值和嵌套向量的创建、清理、失败回滚，以及非法复制、重复移交、借用冲突和私有字段访问。[紧配额示例](../../Tests/fixtures/hashmap-rollback.ac)需要 `--heap-limit 6`，同键覆写成功，新增键和显式扩容失败，旧值仍可移出并再次插入，最终返回 `42`。
