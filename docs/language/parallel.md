# std.concurrency.parallel · 小批量并行

`import std.concurrency.parallel;` 引入[三个声明生成器](../../stdlib/concurrency/parallel.ac)，它们沿用 [std.concurrency.task](../../stdlib/concurrency/task.ac) 和 [std.collections.vec](../../stdlib/collections/vec.ac)。工作函数和合并函数必须是静态名称。调用生成的函数需要 `--allow Thread`。解释器按确定顺序模拟，C11 原生产物为每个成功启动的任务创建一个系统线程。

## 将两个任务作为一个值移交

```accord
import std.concurrency.parallel;

fn above = v: i32 -> i32 { v + 1 }
fn below = v: i32 -> i32 { v - 1 }
fn combine = (a: i32, b: i32) -> i32 { 2 * a - b }
task_pair!(Pair, launch, gather, above, below, combine);

fn main = () -> i32 {
    let source = heap.new(39);
    let pair = launch(source);
    gather(pair)
}
```

两个工作函数分别读到 39，合并结果是 `2 * 40 - 38 = 42`。`launch` 借读同一个 `Owned(i32)`，先启动两个任务，再返回含两个 `Task` 的 `Pair`。`gather` 消费整组，按声明次序取结果，最后由调用线程执行合并。也可以放弃整组，编译器在作用域退出时等待每个未消费的句柄。

[移交与自动等待](../../Tests/fixtures/parallel88-group.ac)演示两种用法。[只取第一个结果后改写输入](../../Tests/fixtures/parallel88-busy.ac)报 `TASK_BUSY`。

## 分段汇总

`parallel_fold!(score, i32, i32, subtotal, append);` 生成 `score`。前一个类型是输入向量的元素类型 T，后一个是段结果与累加器的类型 R。工作函数接收 `(xs: ref Vec(T), lo: usize, hi: usize)`，自行处理半开区间 `[lo, hi)`，返回 R。合并函数接收先前累加器和下一个段结果，返回 R。

```accord
let width: usize = 2;
let answer = score(xs, width, 1);
```

每批先启动两个相邻分段的任务，剩余单段也由工作线程处理。合并严格按从左到右的顺序执行，空输入直接返回初值，宽度 0 按 1 处理。[完整示例](../../Tests/fixtures/parallel88-fold.ac)对 `[1,2,3,1,2]` 分段求和得到 3、4、2，再从初值 1 依次拼成 1342。分段宽度会影响结果，合并函数无须交换律。

## 按原顺序收集可能失败的结果

`parallel_try_map!(doubled, i32, i64, twice);` 生成 `doubled`。工作函数接收 `(xs: ref Vec(i32), i: usize)` 并返回 `Result(i64, AllocError)`。生成的函数借读输入，返回 `Result(Vec(i64), AllocError)`。类型参数可换成相应向量操作与任务签名支持的其他具体类型。

每批至多两个索引，调用线程按索引顺序收取结果。遇到第一个 `Err` 后，部分输出随作用域释放，下一批不会启动。若左侧先返回错误，仍会等待已经启动的右侧任务，放弃其结果。即使输入为空，也申请至少一个元素的容量，成功时输出长度为零。[完整示例](../../Tests/fixtures/parallel88-map.ac)覆盖奇数长度、空向量和失败后重新写入输入。

## 适用范围

三个生成器都不创建线程池，不实现取消和死锁检测。任务启动失败属于现有的 `TASK_START` 致命错误。模板使用 `pair_`、`batch_` 前缀的局部名，避免把与其同名的函数传给生成器。计算很短时，逐项创建系统线程可能得不偿失，可改用较大的分段。

## 复现

先在仓库根目录执行 `lake build accord`。用[专项检查](../../Tests/Checks/CheckParallel.lean)核对批次、线程重叠、自动等待、分配和清理。

```sh
lake env lean --run Tests/Checks/CheckParallel.lean
```

也可以单独运行示例。前三个用例分别输出 42，最后一个应被静态拒绝。缺少 `--allow Thread` 时任务调用也会被拒绝。

```sh
lake exe accord --allow Thread --native Tests/fixtures/parallel88-group.ac
lake exe accord --allow Thread --native Tests/fixtures/parallel88-fold.ac
lake exe accord --allow Thread --native Tests/fixtures/parallel88-map.ac
lake exe accord --allow Thread --check Tests/fixtures/parallel88-busy.ac
```
