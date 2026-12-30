# 用 L2 把行声明展开成多列 Vec

导入 [std.experiments.collections.ecs](../../stdlib/experiments/collections/ecs.ac)，给出一个行类型和一个新表名。宏在编译时读取字段，按名字与类型生成各列。业务函数可以继续用普通结构体，批量读取也能只访问其中一列。

```accord
import std.experiments.collections.ecs;

struct Particle { x: i32, speed: i32, active: Bool }
impl Copy for Particle {}
ecs!(Particle, Particles);
```

生成的表有三个字段，等价于下面的声明。原来的 `Particle` 布局保持不变。

```accord
struct Particles { x: Vec(i32), speed: Vec(i32), active: Vec(Bool) }
```

在返回 `Result(i32, AllocError)` 的函数里，可以这样使用生成的构造函数和方法。

```accord
let world = Particles.try_new(1).try!();
let p = Particle(35, 7, true);
let id = world.try_push(p).try!();
let row = world.get(id);
let x = vec.get(world.x, id);
```

| 操作 | 承诺 |
| --- | --- |
| `Particles.try_new(capacity)` | 每列申请相同的初始容量。中途失败时，已创建的列随作用域退出清理。 |
| `world.try_push(p)` | 成功时返回从 0 开始的行号。某列失败时，逆序弹出这一行已追加的值。原有行和长度不变，扩过容的列可以保留新容量。 |
| `world.get(id)` | 逐列取值并组回 `Some(Particle)`。任一列越界则返回 `None`。 |
| `world.set(id, p)` | 先检查所有列的下标。越界时返回 `false` 且不写入，成功时替换整行并返回 `true`。 |

## 验证和边界

[粒子示例](../../examples/ecs.ac)在容量为 1 的表中追加两个粒子，触发各列扩容。它检查越界写入失败，更新活动粒子，再核对另一行的三个字段。最后直接从位置列读取结果，与原始行上的计算比较。构建后可在仓库根目录复现。

```sh
lake exe accord examples/ecs.ac
lake exe accord --heap-limit 2 examples/ecs.ac
lake exe accord --heap-limit 3 examples/ecs.ac
lake exe accord --heap-limit 4 examples/ecs.ac
```

预期依次输出 `42`、`-1`、`-1`、`42`。预算 2 会在构造第三列时耗尽，预算 3 会在追加第二行的首次扩容时耗尽。示例把分配错误映射为 `-1`。

[回退用例](../../Tests/fixtures/ecs-rollback.ac)把三列初始容量设为 2、2、1。运行 `lake exe accord --heap-limit 3 Tests/fixtures/ecs-rollback.ac`，第二行前两列写入后，末列扩容失败。用例核对三列长度、首次插入的数据和错误类型后返回 `42`。将预算调到 4 则成功追加，读回新行并返回 `43`。

生成器使用 `fields_of`、`implements` 和 `quote`。生成的构造函数逐列调用 `Vec.try_new` 和预置的 `try!`，读取方法用两臂匹配绑定各列的值。追加失败时需要撤销前面的修改，所以追加方法保留显式 `match`。

本实验只实现 ECS 常用的列式存储。输入须为字段可见、非空、显式实现 `Copy` 的结构体，每个字段也须可复制并能用作 `Vec` 元素。生成器用字段名绑定局部变量，请为它保留 `ecs_` 前缀。各列对当前模块可见，单独增删某列会破坏行号对应关系。用生成的方法增行，按列访问时保持长度和次序。示例没有实现实体删除、世代 ID、组件查询或对现有程序的自动改写。
