# 范围、向量枚举与闭包

导入 [std.collections.iter](../../stdlib/collections/iter.ac) 会一并加载 [std.collections.vec](../../stdlib/collections/vec.ac)。下面把向量里的 10 和 12 各加 10，再从左到右相加，结果为 42。闭包 `add_ten` 捕获了第一个参数，映射时只接收当前元素。

```accord
import std.collections.iter;

fn shift = by: i32 -> x: i32 -> i32 { x + by }
fn add_pair = (sum: i32, x: i32) -> i32 { sum + x }

fn calculate = () -> Result(i32, AllocError) {
    let xs = Vec.try_new(i32, 2).try!();
    let first = xs.try_push(10).try!();
    let second = xs.try_push(12).try!();
    let add_ten = shift(10);
    let ys = xs.try_map(i32, add_ten).try!();
    let total = ys.fold(0, add_pair);
    Ok(total)
}

fn main = () -> i32 {
    let result = calculate();
    match result {
        Ok(total) => { return total; }
        Err(_) => { return -1; }
    }
}
```

`try_push` 是 `Vec(T)` 的固有方法。`try_map` 和 `fold` 分别来自 `std.collections.iter` 的 `TryMap` 与 `Foldable`，只导入 `std.collections.vec` 时没有这两个扩展。`xs.try_map(i32, add_ten)` 中的 `i32` 是静态类型实参。显式调用也可写 `iter.try_map(i32, xs, add_ten)` 和 `iter.fold(ys, 0, add_pair)`。见[向量与哈希表合用的示例](../../examples/collection-methods.ac)。

## 用下标遍历

| 调用 | 行为 |
| --- | --- |
| `Iterator.range(start, stop)` | 返回 `Iterator`，依次给出 `[start, stop)` 内的 `usize`。起点大于或等于终点时范围为空。 |
| `iter.next(it)` | 推进游标，返回 `Some(i)`。耗尽后重复调用都返回 `None`。 |
| `Iterator.indices(xs)` | 取向量当前长度，等同于 `Iterator.range(0, vec.len(xs))`。 |
| `iter.enumerate(it, xs)` | 推进游标，返回 `Option(IterItem(T))`。匹配到 `Some(item)` 后，通过 `item.index` 和 `item.value` 读取下标与元素副本。 |

`Iterator` 可以复制，每份副本独立前进。用 `Iterator.range` 或 `Iterator.indices` 创建游标，位置与上界字段只在模块内可见。游标没有保存向量的借用，`iter.enumerate` 每次都从传入的向量取值。创建游标之后追加的元素不会扩大原范围，尚未访问的位置会读到最新内容。若下一个位置已经越界，枚举返回 `None` 并结束该游标，之后再追加也不会恢复。

`Iterator.indices` 只看长度。枚举、折叠和映射会读取元素，要求输入类型实现 `Copy`。要从向量移出独占资源，可使用 [vec.pop](README.md#动态向量)。

## 用闭包处理一组值

- `iter.fold_range(it, seed, f)` 对游标剩余的每个下标调用 `f(acc, i)`。按值传入游标，调用方的位置保持不变。
- `iter.fold(xs, seed, f)` 对每个元素调用 `f(acc, x)`。两种折叠都按下标递增的顺序进行，初始累加值为 `seed`，累加类型须实现 `Copy`。空输入直接返回 `seed`。
- `iter.try_map(U, xs, f)` 顺序调用 `f(x)`，返回 `Result(Vec(U), AllocError)`。结果元素类型 `U` 需显式指定、实现 `Copy` 且可存入向量。先为结果预留空间，预留失败时返回 `Err` 并跳过回调，输入向量仍由调用者持有。空向量也会申请一个元素的容量，返回长度为零的向量。

[完整示例](../../Tests/fixtures/iter86.ac)用 `iter.fold_range` 反复调用捕获 `mut Owned(i32)` 的闭包，离开闭包作用域后才读取调用次数。向量版本可传普通函数和捕获标量的闭包。当前编译器不能同时特化资源闭包和 `Vec` 形参。闭包也不能保存 `ref`，详见[闭包与归还](README.md#复合数据和资源闭包)。

在仓库根目录用 `lake exe accord Tests/fixtures/iter86.ac` 运行，预期输出 `42`。用 `--check` 检查[复制独占元素](../../Tests/fixtures/iter86-owned.ac)、[捕获借用](../../Tests/fixtures/iter86-ref.ac)、[过早访问独占捕获](../../Tests/fixtures/iter86-busy.ac)和[直接读取游标字段](../../Tests/fixtures/iter86-private.ac)，预期分别报 `COPY`、`CAPTURE_REF`、`CAPTURE_BUSY` 和 `ITER_PRIVATE`。
