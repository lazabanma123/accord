# Accord L1 参考解释器与 C11 后端

在仓库根目录执行 `lake build`。需要原生 CLI 时另行执行 `lake build accord`，以下命令中的 `lake env lean --run Main.lean` 可换成 `lake exe accord`。随后运行 [move.ac](../../examples/move.ac)。

```sh
lake env lean --run Main.lean examples/move.ac
lake env lean --run Main.lean --trace examples/move.ac
lake env lean --run Main.lean --check examples/move.ac
```

同一入口可用 [`--incremental`](../../Accord/Incremental.lean) 复用上次成功检查的结果，覆盖 `--check`、`--emit-c`、`--emit-header`、`--emit-lib` 和 `--build`。每次请求都重新读取可达文件并选择最近的 `default.ach`。源码发生变化时，复用满足条件的模块解析结果与函数降级结果，再做整体检查。

运行 `lake exe accord --incremental --check examples/move.ac` 后，每次保存文件，在标准输入中单独输入一行 `build`。每次请求返回一行 JSON。输入 `reset` 清空会话缓存，输入 `quit` 退出。失败的请求保留上次成功的快照。可用[增量检查测试](../../Tests/Checks/CheckIncremental.lean)和[原生产物复用测试](../../Tests/Checks/CheckIncrementalBuild.lean)核对。

通过检查后，可选择下列命令。`--native` 和 `--build` 需要 [Clang 工具链](../../Accord/Backend/Native.lean)。Windows x64 使用 Lean 随附的 Clang 和 LLD，请在装有 C++ 工具和 Windows SDK 的 x64 Developer PowerShell 中运行。其他平台从 `PATH` 查找 `clang`。

| 命令 | 行为 |
| --- | --- |
| `lake exe accord --emit-c examples/derive.ac` | 标准输出只写入完整的 C11 源码 |
| `lake exe accord --native examples/derive.ac` | 在临时目录编译运行，传回程序的输出与退出码 |
| `lake exe accord --build demo.exe examples/derive.ac` | 保存独立程序，不运行入口。输出目录须存在、与临时目录同卷并支持硬链接，已有文件受到保护 |
| `lake exe accord --stack-reserve 16777216 --native Tests/fixtures/frames-render.ac` | Windows x64 的 Clang 链接器为程序预留 16 MiB 栈。也适用于 `--build`，省略时保留平台默认值。见[栈预留大小测试](../../Tests/Checks/CheckStackReserve.lean) |

静态检查失败和后端暂不支持的可达操作都返回 1，后者带有 `C11` 诊断，不会自动改用解释器。命令参数、调用工具链或写文件失败返回 2。默认原生程序正常时打印 Accord 入口的值并返回 0。导入 `std.platform.process` 或 `std.platform.io` 后，原生入口直接返回进程退出码。除零等运行错误写到标准错误并返回 1。

普通运行把 `main` 的返回值 `42` 打印到标准输出。加 `--trace` 后，成功运行的资源事件写到标准错误。加 `--check` 会完成编译期求值和检查，跳过运行期入口，成功输出 `OK`。退出码 0 表示成功，1 表示源程序检查或执行失败，2 表示命令用法或文件读取错误。

```accord
fn add = x: i32 -> y: i32 -> i32 {
    x + y
}

fn main = () -> i32 {
    let a = heap.new(7);
    let b = a;
    b.write(add(b.read(), 35));
    b.read()
}
```

`let b = a` 把原来存有 7 的槽位交给 b。轨迹中只有一次对象创建，退出时也只有 b 负责这次释放。

```text
C heap
C a = 7
Move a -> b
R b = 7
W b = 42
R b = 42
F b
F heap
```

## 本地模块

标准库和项目内文件都按目录层级导入。每一级目录对应路径中的一段，最后一段是文件名，省略 `.ac`。从子目录发起导入也使用同一源码根。

| 源文件 | 在文件头导入 | 绑定模块 |
| --- | --- | --- |
| `stdlib/collections/vec.ac` | `import std.collections.vec;` | `let v = import!(std.collections.vec);` |
| `src/math/digits.ac` | `import math.digits;` | `let d = import!(math.digits);` |

在[入口](../../examples/imports/src/main.ac)和其他 `.ac` 文件开头写 `import math.digits;`，从同一个源码根加载 [math/digits.ac](../../examples/imports/src/math/digits.ac)。源码根按[目录源码前缀](#目录源码前缀)的规则从入口确定。路径由点分隔的标识符组成，`std.*` 保留给内置标准库。跨项目导入需要声明[本地包依赖](#本地包依赖)。每个模块的实际路径都必须留在所属包的源码根内。

- 直接导入可使用依赖的 `pub fn`、`pub struct`、`pub enum` 和 `pub interface`。公开枚举带出变体，公开接口带出方法。普通名字默认私有。模块之间不自动转发导入。依赖的公开签名不能直接提及本文件的私有类型。
- 只有入口能声明 `main`。依赖的 `pub fn` 供调用方使用。`--api` 和 C 导出只公开入口选择的函数。授权仍由调用命令指定。
- 多条依赖路径到达同一个模块只加载一次。同文件重复开放导入、循环导入、同一包内两个不同模块路径指向同一实际文件都会报错。入口项目只用开放导入时仍共用顶层名字表，项目内跨文件同名声明即使私有也会冲突。
- 每个文件分别选前缀并展开 L2 宏。一个模块导入的宏不改变另一个文件的语法。前缀里的普通声明会随每个文件各插入一次，共享实现应移入独立模块。前缀导入同目录模块时应留意该模块也会继承前缀，可能形成自导入。

用 `let m = import!(math.full);` 把模块绑定到文件、函数或块中，只通过 `m.add` 等限定名访问公开成员。不同的绑定模块可以各有同名函数和私有辅助函数。同一路径可取多个别名。可以写 `let a = m;` 或 `let plus = m.add;`。标准库也支持 `let s = import!(std); let i = s.numeric.int;`。单独的目录不能充当普通模块。旧短路径须改为[目录中的完整路径](../../stdlib/README.md)。函数名保持不变，例如导入 `std.collections.vec` 后仍写 `vec.len(xs)`。

参数 `m: Module` 只在编译期使用。调用时一次给齐实参，编译器按模板和模块路径组合生成函数，别名复用同一实例。实例数受 `--l2-instances` 限制。运行时不能传递、储存或返回模块。见[按模块选择加法](../../examples/module-values/src/main.ac)。

分别运行 `lake env lean --run Tests/Checks/CheckImports.lean` 和 `lake env lean --run Tests/Checks/CheckModuleValues.lean` 验证[开放导入](../../Accord/Frontend/LocalModules.lean)和[绑定模块](../../Accord/Frontend/ModuleValues.lean)。

## 本地包依赖

假设 `editor/`、`rope/` 和 `sumtree/` 并排放置。每个包在根目录放一份 `accord.toml`，源码放在 `src/`。没有依赖时清单可以留空。在 [editor/accord.toml](../../examples/packages/editor/accord.toml) 中声明 Rope 的位置。

```toml
[dependencies]
rope = { path = "../rope" }
```

[编辑器入口](../../examples/packages/editor/src/main.ac)写 `import rope.text;` 就能调用 [rope/src/text.ac](../../examples/packages/rope/src/text.ac) 公开的 `line_count`。也可以写 `let r = import!(rope.text);`，然后调用 `r.line_count(18, 23)`。包名后必须写模块路径。

Rope 在[自己的清单](../../examples/packages/rope/accord.toml)里声明 SumTree。编辑器无需重复声明。若编辑器也想直接导入 `sumtree.summary`，就要在自己的清单里写出这项依赖。从仓库根目录运行下面的示例，检查输出 `OK`，执行返回 42。

```sh
lake exe accord --check examples/packages/editor/src/main.ac
lake exe accord examples/packages/editor/src/main.ac
```

- `path` 相对于声明它的清单目录。只支持本地相对路径，依赖目录必须包含 `accord.toml` 和 `src/`。编译器逐份检查清单，拒绝包依赖环。实际源码按导入加载，同一实际目录下的同一模块只加载一次。
- 左边的名字是当前包的别名，须为合法标识符，不能使用 `std` 或与源码根下的模块、目录重名。可以换别名，目录名无需和它一致。
- 包内的 `import util;` 从本包的源码根查找。各依赖包可以有同名模块和私有函数。如果两个模块都公开了 `get`，用 `import!` 分别绑定后调用。入口仍负责授予所需能力。
- 入口优先读取源码根内的清单。若根为 `src/` 且自身没有项目标记，也会查它的直接上级。独立文件和没有清单的项目仍能照常运行。增量构建每次重读清单，修改本地依赖后可以直接重新构建。

## 目录源码前缀

在 `src/default.ach` 放入共享源码后，子目录的 `.ac` 文件自动使用它。从源文件所在目录向上找到第一份 `default.ach` 就停止。子目录的文件完整覆盖上层，空文件也生效。无需 `include`。例如在仓库根目录运行以下命令，结果为 36。

```sh
lake exe accord --trace examples/modules/src/main.ac
```

- CLI 默认以向上遇到的第一个 `src` 目录或含 `accord.toml`、`.git` 的目录为查找边界，包含该目录。读取上一级的包清单不会扩大前缀查找范围。都没有时，文件位于当前工作目录树内就以工作目录为界，否则只查源文件所在目录。
- 非标准布局可用 `lake exe accord --source-root DIR --check FILE.ac`。DIR 必须包含源文件。它替代 `src` 约定，遇到更近的项目标记依然停止。路径按实际文件解析，拒绝指向边界之外的前缀。
- 两份源码按顺序分词后拼接，诊断保留各自的文件名和行号。前缀可以包含普通声明或导入。拼接后仍要求导入位于所有声明之前，重名和重复导入照常报错。直接传入 `.ach` 时只读取它自身。
- 所有接收源码的 CLI 模式使用同一规则。`--api-diff` 只读 JSON。Lean 中直接传入字符串时不访问文件系统。需要目录语义时先用 `Accord.SourceText.load` 加载。

## 标准库

按[标准库目录](../../stdlib/README.md)选择模块，在文件开头按组导入。标准库依赖自动加载一次，导入后直接使用函数和枚举变体的名字。

```accord
import std.numeric.int;

fn main = () -> i32 {
    let r = checked_add(7, 35);
    match r {
        Sum(x) => { return x; }
        Overflow => { return 0; }
    }
}
```

- [UTF-8 文本](string.md)。`std.text.str` 借读字面量，`std.text.string` 管理可增长的 UTF-8 字符串，`std.text.utf8` 校验字节区间。
- [十进制格式化与解析](format.md)。`std.text.fmt` 提供整数 `Display`、十进制输出和有界解析。
- [哈希表与集合](hashmap.md)。`std.core.hash`、`std.collections.hashmap` 和 `std.collections.set` 支持自定义键、查找、删除和扩容。
- [迭代器与闭包](iter.md)。`std.collections.iter` 提供范围、枚举、折叠和可失败的向量映射。
- [文件、回环发送与计时](platform87.md)。`std.platform.fs`、`std.platform.net`、`std.platform.time` 分别使用 `IO`、`Net`、`Time` 授权。
- [双任务与分段并行](parallel.md)。`std.concurrency.parallel` 将任务组成一对并按输入顺序汇总。
- [三角函数与数值转换](math89.md)。`std.numeric.math` 和 `std.numeric.num` 提供有限范围的三角函数、取整、转换和 binary32 舍入。
- [std.numeric.math](../../stdlib/numeric/math.ac) 提供 `math.abs`、`math.floor`、`math.sqrt`、`math.atan2`、`math.tan_reduced`、`math.exp` 和 `math.log`。这些纯标量函数可在工作线程使用。近似函数不保证正确舍入。`math.tan_reduced` 的输入为绝对值不超过 `1.0471975511965979` 的弧度，超出范围返回 NaN。见[工作线程示例](../../Tests/fixtures/math-task.ac)和[浮点误差对照](../../Tests/Checks/CheckMath.lean)。
- [std.numeric.int](../../stdlib/numeric/int.ac) 的 `checked_add` 接受两个 `i32`，返回 `CheckedI32`。溢出得到 `Overflow`，成功得到 `Sum(n)`。调用者要在取值时覆盖两种结果。
- `int.min(x, y)`、`int.max(x, y)` 和 `int.clamp(x, lo, hi)` 的参数和结果同为一种整数类型，支持 `i8` 至 `i64`、`u8` 至 `u64` 和 `usize`。`clamp` 等价于 `int.min(int.max(x, lo), hi)`，上下界相等或颠倒时返回 `hi`。见[极值测试](../../Tests/fixtures/integer-limits.ac)。
- [std.memory.mem](../../stdlib/memory/mem.ac) 的 `let old = exchange(a, b);` 接受两个已绑定的 `Owned(i32)`。b 移入 a，原对象交给 old。此后原名 b 失效。`exchange(a, a)` 报 `ALIAS`。要[交换两个对象](../../examples/mut-swap.ac)，可以写 `b = exchange(a, b);`，在同一条语句中补齐 b。见[组合示例](../../examples/stdlib.ac)。
- [std.core.option](../../stdlib/core/option.ac) 提供 `Option(T)`，用 `Some` 或 `None` 表达有值与无值。
- [std.core.result](../../stdlib/core/result.ac) 提供 `Result(T, E)`，用 `Ok` 和 `Err` 分别交付成功值与错误值。见[两条路径归还同一个堆对象](../../examples/result.ac)。
- [std.memory.alloc](../../stdlib/memory/alloc.ac) 提供 `Allocator` 和 `HeapAlloc`，并导入 std.core.result。
- [std.core.release](../../stdlib/core/release.ac) 允许结构体实现[自动清理](#自动清理)。
- [std.lang.reflect](../../stdlib/lang/reflect.ac) 提供[编译期反射和派生](#l2-声明生成器)。
- [std.concurrency.task](../../stdlib/concurrency/task.ac) 提供[任务句柄、启动和等待](#任务与等待)。[std.concurrency.parallel](../../stdlib/concurrency/parallel.ac) 提供[分段并行](parallel.md)。
- [std.collections.vec](../../stdlib/collections/vec.ac) 提供可扩容的 `Vec(T)`，见[动态向量](#动态向量)。
- [std.memory.arena](../../stdlib/memory/arena.ac) 导入 `std.memory.owned`，提供固定容量的 `Arena` 和 `Arena.try_new`。见[父子一同返回](../../examples/arena.ac)。
- [std.memory.owned](../../stdlib/memory/owned.ac) 导入 std.memory.alloc，提供[可失败的构造函数](#分配与初始化) `try_new`。

未知模块、重复导入、在声明后导入和顶层重名会报 `IMPORT`。当前导入 `std.numeric.int` 时不能在顶层重新定义 `add_overflow`，导入 `std.memory.mem` 时同理不能重新定义 `replace`。局部名字仍可遮蔽。库函数不会自动成为调用方的公开 API。修改库源码后重新构建解释器即可，运行时无需指定库路径。

计数池、标记清扫、图、列式存储和部分声明宏已移至 `accord-boost`。参见[外部扩展迁移表](../../stdlib/README.md#外部扩展)。

## 特化与编译期执行

[SICP 求值器实验](../../examples/SICP.md)用普通函数表示 Lisp 的表、闭包和环境。同一份 eval/apply 分别在 L1 与 L2 运行，另有一份用 Lisp 表达的一元求值器。

[接口示例](../../examples/specialize.ac)为 `Owned(i32)` 选中一个会写回的实现。同一份源码中的 `score(x)` 两次调用共用一个对象，读到 21 和 22。接口、实现与调用者都要提供匹配的权限。`impl` 的形参修饰必须与接口一致。

```accord
import std.lang.contract;

interface Score { fn score: mut Self -> i32; }
impl Score for Owned(i32) {
    fn score = x: mut Owned(i32) -> i32 { x.write(add(x.read(), 1)); x.read() }
}
pub fn twice = x: mut T -> i32 restrict!(Score, T) {
    let a = score(x);
    let b = score(x);
    add(a, b)
}
```

- 函数可以省略由值参数确定的类型形参。例如 `fn id = x: T -> T { x }` 可以直接调用 `id(42)`。当前原型把入参类型中未声明的单个大写字母当作类型变量。同模块已声明的结构体和枚举优先。较长的变量名可以通过接口约束或显式类型形参引入。
- L2 先匹配 `Vec(T)`、`Result(T, E)`、`Option(Owned(T))` 等数据类型，再用裸形参补齐其余变量。每个变量必须对应同一种类型。数字字面量按特化后的形参类型检查。只出现在返回值里的类型仍须显式声明和传入，类型构造器参数也保留显式写法。
- 当前原型在调用点给齐特化所需的各组实参。可以从以 `Self` 为第一参数的方法调用推导简单约束。接口重名、重复实现、签名不符、缺失实现和歧义都须处理。复杂约束请写 `restrict!(Score, T)`。也可写显式类型参数，如 `fn id = T: Type -> x: T -> T { x }` 与 `id(i32, 42)`。
- [高阶类型示例](../../examples/hkt.ac)把 `Both` 与 `Left` 作为不同的 `Type -> Type` 实参。两者在 i32 上都用已有的具体 Pair 结构，分别更新两个字段或仅左侧字段。经高阶形参传递时仍只接受这种一元构造器对 i32 的应用。类型实参在进入普通调用前消去。实例先登记再处理函数体，相同的递归实例可以回到已登记的过程。
- [语法展开](../../Accord/Frontend/Syntax.lean)使用 `fn sq = x: Expr -> Expr { quote { mul(#x, #x) } }` 和 `sq!(tick(c))`。调用参数按语法插入，tick 会执行两次。若只想执行一次，先用 let 绑定值。Stmt 插入时带独立作用域，Decl 生成一项声明，Decls 可以生成多项。[生成实现的例子](../../examples/generated.ac)先展开再选择实现。每次展开给模板中的单名 let 分配独立名字。暂不支持完整的定义处名字解析、跨模块卫生、导出表达式和语句模板或任意代码操作语法树。同名的普通 Expr 结构可以单独使用，与语法模板同时声明时拒绝。
- [静态长度示例](../../examples/staging.ac)在 `let A = make_array(n)` 需要长度，会沿直接调用回溯到 `let n = bump(31)`。编译期解释 bump 一次，把整数结果带回生成物。L2 用 `Array(i32, n)` 和 `array_len(A)` 检验静态长度。该布局求值路径只传递整数。无法确认写回或分支后的值时保守拒绝。L2 辅助函数限可独立检查的普通函数，允许自身的循环、递归和临时堆。L2 不允许执行外部调用，L1 的授权不会传给编译器。
- L1 的 [`Array(u8, 4096)`](../../Tests/fixtures/arrays.ac) 是定长整数数组。用 `array_repeat` 初始化，`array_get` 读取，`array_set` 返回写入后的数组。下标可以用十六进制字面量，读取的整数可直接参与[位运算](../../Tests/fixtures/bits/chip8.ac)。
- [检查入口](../../Accord/Frontend/Stage.lean)将具体程序交给既有的调用、所有权和投影检查。`--check` 和 `--api` 都会执行所需的 L2 计算，运行期的 main 只在执行模式调用。

```sh
lake env lean --run Main.lean --l2-steps 100000 --l2-heap 1 --l2-instances 1 --heap-limit 0 examples/staging.ac
```

输出 42。三个 L2 选项放在运行模式之前，分别限制累计解释和类型展开步数、同时存活的模型堆对象和新建的泛型或静态值实例，默认值为 100000、256、256。独立的语法展开上限为 1024 次及累计 200000 个展开体词法单元。运行期的 `--heap-limit` 单独计算。超限中止本次检查，不能据此判断程序是否终止。这些配额不限制宿主进程的全部内存、解析深度或编译用时。

### 类型函数与类型查询

`Type` 是 L2 保留字。普通函数的参数、返回值和局部标注里可以写类型函数调用。用类型函数选择表示方式，用 `restrict!(Copy, T)` 限制合法输入。

```accord
fn Container = T: Type -> Type {
    if implements(T, Copy) { return T; }
    return Owned(T);
}

fn pass = x: Container(T) -> Container(T) { x }
```

[完整程序](../../examples/type-flow.ac)中，传入 `i32` 得到 `i32`，传入 `Owned(Frame)` 得到 `Owned(Frame)`。后者推得 `T = Frame`。这只决定签名，调用者仍须自行构造实参。类型函数不会隐式分配内存。

- 私有类型函数接收一个或多个 `Type`，支持类型绑定、数据类型应用、嵌套类型函数和有返回值的条件分支。条件可以使用 `implements(T, Copy)`、`equal(T, i32)` 及 `not`、`and`、`or`。不同结构体即使字段相同也不相等。别名保留原类型身份，泛型数据还比较每个实参。
- 可以写 `let A = type_of(heap.new(42));`，随后用 `A` 标注一个 `Owned(i32)`。也可把 `type_of(x)` 传到显式类型参数位置。查询需要表达式本身能确定类型，检查名字、类型和可用性，运行时不执行表达式。已移交的名字和缺少上下文的 `None` 都会被拒绝。空结构体可以用 `Empty()` 构造，取类型时用 `let A: Type = Empty;`。
- `keep(None, n)` 中，若形参为 `Option(T)`、`T`，后面的 `n` 能为 `None` 提供类型。绑定标注、赋值目标和函数返回类型也能为直接调用补足信息。没有依据时不会从后续语句猜测。两个分支即使产生相同布局，也可能对应不同的类型参数，见[歧义反例](../../examples/invalid/ambiguous-type.ac)。
- 当前只解释上述类型表达式子集。递归类型函数被拒绝，条件展开消耗 L2 步数。泛型数据声明的字段、任意 L2 过程和高阶类型构造器没有全部接入这条路径。带载荷的复合实参仍建议先单独绑定。


### 后缀模板

本地模板的第一个参数为 `Expr`、结果为 `Expr` 或 `Stmt` 时，可将第一个实参写在点号前。下面的 `main` 等价于直接返回 `plus!(add(38, 3), 1)`，结果为 42。

```accord
fn plus = x: Expr -> n: Expr -> Expr { quote { add(#x, #n) } }
fn main = () -> i32 { add(38, 3).plus!(1) }
```

模板按语法插入接收者。若模板多次使用 `#x`，接收者也可能多次求值。需要保证只求值一次时先用 `let` 绑定。[错误传播](#错误传播)的预置模板只插入一次接收者。

### 声明与模块模板

[示例前缀](../../examples/modules/src/default.ach)里的模板接收后续声明。`#source` 把它们插回生成的函数之后。对应的[主文件](../../examples/modules/src/main.ac)只写 `fn main = () -> i32 { square(6) }`。

```accord
import std.lang.contract;

fn provide_square = source: Decls -> Decls {
    quote {
        pub fn square = x: i32 -> i32 requires!(x > 0) { mul(x, x) }
        #source
    }
}

provide_square!();
```

- 显式传入单条声明可以写 `fn expose = item: Decl -> Decl { quote { pub #item } }`，然后调用 `expose!(fn value = () -> i32 {42});`。`Decl` 只接受一条声明，`Decls` 可以接收多条。
- 对只有一个 `Decls` 参数且返回 `Decls` 的模板，顶层 `name!()` 或 `name!();` 使用余下的声明序列。已处理的导入、已收集的语法模板定义和调用之前的普通声明不包含在内。
- 连续的 `first!(); second!();` 依次处理同一段后续声明，second 接收 first 的输出。模板可用 `#source` 保留输入，也可替换整个片段。每次变换消耗 L2 展开次数和词元预算，最终程序仍须通过常规检查。

## L2 声明生成器

普通模块和路径依赖可以用 `pub fn` 导出结果为 `Decl` 或 `Decls` 的声明生成器和声明模板。例如在 `rules.ac` 里定义

```accord
pub fn provide = () -> Decl { quote { fn answer = () -> i32 { 42 } } }
```

在另一个文件中直接导入后调用

```accord
import rules;
provide!();
fn main = () -> i32 { answer() }
```

声明宏只随直接 `import` 进入当前文件。私有宏、间接依赖和 `import!` 取到的模块值不会带入可调用的宏。生成的名字在使用处解析，所需的其他库和宏也要在那里导入。同名宏报错。宏可以接收直接导入的非泛型结构体或枚举名，无法借此读取其他模块的私有字段。生成物继续接受普通可见性、资源和能力检查，展开使用同一份 L2 预算。可运行的边界用例见[路径包测试](../../Tests/Checks/CheckPackages.lean)。

```accord
import std.lang.reflect;
import std.core.eq;

struct Point { x: i32, y: i32 }
derive!(Copy, Point);
derive!(Eq, Point);
```

[运行派生示例](../../examples/derive.ac)。`Copy` 生成普通空实现，字段必须能复制。`Eq` 遍历字段并生成逐项比较。带类型实参时写 `derive!(Copy, Pair(i32));`。类型反射的快照包含导入项和调用点之前的声明。

[自定义生成器](../../examples/reflect.ac)的形参可用 `Type`、`Interface` 或 `Identifier`，返回 `Decl` 或 `Decls`。在顶层用 `!` 调用。`quote { ... }` 构造语法片段，`#name` 插入已绑定的名称、类型或片段。可以先拼出若干语句，再返回完整声明。返回的声明需重新通过普通检查。本阶段不执行目标程序的函数和 FFI。

| 查询 | 可读内容 |
| --- | --- |
| `fields_of(T)` | 结构体的只读字段视图。用 `for f in fields_of(T)` 依次取得 `f.name`、`f.ty`。 |
| `methods_of(T)` | 已匹配接口的只读方法视图。用 `for f in methods_of(T)` 取得 `name`、`owner`、`signature`、`result` 和 `unary`。 |
| `implements(T, I)` | 当前具体类型是否已有满足条件的实现。返回 Bool。 |

`for` 按视图类型选择读取方法，在进入循环时只求值一次。可以写 `let fields = fields_of(T);` 再写 `for f in fields { ... }`。字段、方法、声明、参数、语句和表达式视图都支持这种写法，生成的 L1 代码不保留遍历方法。

视图有 `len`，用 `field_at(view, i)` 或 `method_at(view, i)` 访问，下标越界中止展开。模块变换还可遍历下文的声明视图。导入 `std.collections.vec` 后可在生成器中使用 `Vec(Field)`。只读句柄不能手工构造或传给 L1。声明生成物可以调用[预置传播模板](../../stdlib/core/propagation.ac)，沿用本次 L2 剩余的展开次数和词元预算。生成物不能再触发用户模板或声明生成器。

### 声明反射

导入 `std.lang.reflect`，让生成器的最后一个参数为 `source: Decls`，返回 `Decls`。普通参数仍写在调用点，最后的声明序列由编译器补齐。连续的此类调用按书写顺序处理同一段后续源码。普通声明生成器调用应放在它们之前，词元模板先展开。

- `for d in declarations_of(source)` 遍历声明。也可用 `decl_at(view, i)` 读取第 i 项。
- `match d` 可解构 `Function(f)` 或 `Other(raw)`。后者保留整段声明，包含结构体、枚举、接口、实现和外部声明等。
- 函数视图有 `name`、`empty`（零参数）、`raw`（整条声明）、`head`（含等号）、`params`、`result`（含契约）和 `body`（含花括号）。可以把字段绑定到局部变量，使用 `quote { #head #params -> #result #body }` 重建函数。
- `name_is(f.name, quote { main })` 比较名称。`prepend_calls(f.raw, names, dep)` 返回改写后的函数体。目标 `names` 是用 quote 拼出的空格分隔名称序列，`dep` 是待插入的标识符。改写只匹配直接调用，跳过被局部绑定遮蔽的函数。把选定函数直接当值传递时拒绝改写。

直线函数另有三种[只读视图](../../stdlib/lang/declarations.ac)，都可用 `for` 或下标读取。

- `parameters_of(f.raw)` 提供未分组按值参数的 name 和 ty。用 `syntax_is` 比较两个片段的词元序列。
- `statements_of(f.body)` 仅接收无标注 let 和返回。binding 是绑定名，返回语句的 binding 为空。result 指向最后一个计算步骤。
- `expressions_of(s)` 按从左到右、先实参后调用的顺序提供 target、op 和 args。literal 表示整数，call 表示直接调用，两者都为假时为变量。args 中的名字来自此前的 target，无参调用保留 ()。这些是定型前的语法信息。生成器负责决定如何使用临时值，尤其要考虑 Move 和参数写回。

## 参数组与调用

[groups.ac](../../examples/groups.ac)、[curry.ac](../../examples/curry.ac) 和 [calls.ac](../../examples/calls.ac) 都返回 42。入口为 `fn main = () -> i32`。调用写成 `f(a, b)`，括号内的逗号分隔实参。函数声明用 `->` 划分参数组。一次调用可以传入一组或多组完整的实参。

```accord
fn add = x: i32 -> y: i32 -> i32 { x + y }
fn pair = (x: i32, y: i32) -> i32 { x + y }
fn offset = x: i32 -> (i32 -> i32) { add(x) }
fn main = () -> i32 {
    let inc = add(1);
    pair(1, 2);
    inc(41)
}
```

- `add(1)` 保存已求值的 1。调用 `inc(41)` 才执行函数体。`add(1)(41)` 分两次调用，`add(1, 41)` 一次传入两组，结果相同。`pair(1)` 缺少同组实参，报 `ARITY`，即使写 `pair(1)(41)` 也一样。混合写法 `x: i32 -> (y: i32, z: i32) -> i32` 只允许在交接 x 以后暂停。
- 形参具名，末尾的 `->` 后写返回类型。返回或接收函数值时把函数类型括起来。当前原型用 `(i32, i32 -> i32)` 表示同组双参回调，`(i32 -> (i32 -> i32))` 表示可分两次应用，`(() -> i32)` 表示零参回调。
- `f` 取函数值，`f()` 调用零参函数。`()` 本身表示单位值，`Ok(())` 将它作为一个实参。`f(-1)` 传入负数，`f - 1` 表示减法。
- `pair(inc(2), 39)` 先计算 `inc(2)`，再求第二个实参，最后调用 `pair`。同一套括号写法也用于类型应用 `Result((), E)`、构造 `Some(42)` 和宏调用 `derive!(Copy, Point)`。
- `f(x);` 求值后丢弃结果，拒绝丢弃未完全应用的函数值。`return expr;` 和块尾无分号表达式都从函数返回。具名函数和匿名函数声明返回 `()` 时可以自然结束，等价于在可达的函数末尾写 `return ();`。其他返回类型的每条正常结束路径都要给出返回值，包括 `Result((), E)`。支持递归、局部块、`if`、`else`、`while`、`break;`、`continue;` 和赋值。同层已移交的名字可以重新声明，内层可以遮蔽外层。

旧版的空格调用和 `|?` 已移除。迁移宏时，`derive! Copy Point` 写成 `derive!(Copy, Point)`。迁移时要区分零参函数与带单位载荷的构造器。零参调用 `f ()` 写成 `f()`，构造 `Result((), E)` 的成功值 `Ok ()` 写成 `Ok(())`。具名形参仍不接受 `x: ()`。枚举的构造与匹配都写成 `Some(x)`，无载荷的 `None` 可以保留原样。错误传播的适用位置见[错误传播](#错误传播)。

### 方法调用

[计数器示例](../../examples/methods.ac)里，`Counter.new(20)` 创建值，`c.bump(1)` 写回 21，`c.measure()` 借读它并返回 42。

```accord
struct Counter { value: i32 }

fn twice = x: i32 -> i32 { x * 2 }
fn Counter.new = n: i32 -> Counter { Counter(n) }

impl Counter {
    fn bump = (c: mut Counter, delta: i32) -> () {
        c.value = c.value + delta;
    }
}

interface Measure { fn measure: ref Self -> i32; }
impl Measure for Counter {
    fn measure = c: ref Counter -> i32 { twice(c.value) }
}

fn main = () -> i32 {
    let c = Counter.new(20);
    c.bump(1);
    c.measure()
}
```

| 声明 | 调用 | 作用 |
| --- | --- | --- |
| `fn twice` | `twice(n)` | 模块函数。首参的类型不会使它自动成为方法 |
| `fn Counter.new` | `Counter.new(n)` | 关联函数。点号左边是类型名，不传入实例 |
| `impl Counter { … }` | `c.bump(1)` | 固有方法。接收者是第一个运行期参数，可按值移交、用 `ref` 借读或用 `mut` 写回 |
| `impl Measure for Counter { … }` | `c.measure()` 或 `Measure.measure(c)` | 接口扩展。接口签名中第一个运行期参数须为 `Self` 才能点调用 |

关联函数和固有方法跟随结构体或枚举在同一文件定义。对外调用时公开类型和对应的 `pub fn`。泛型固有方法写在 `impl Box(T)` 内，沿用类型声明的形参。关联函数的前缀必须和类型声明逐字一致。导入 `std.collections.vec` 后写 `Vec.try_new(i32, 4)`，写成 `vec.try_new` 会报错。若用 `let v = import!(std.collections.vec);` 绑定模块，则写 `v.Vec.try_new(i32, 4)`。已创建的值可写 `xs.len()`，也保留实例方法的库入口 `vec.len(xs)`。

跨模块扩展请定义接口并实现它。普通导入使公开接口在本文件可见。通过模块别名构造的值仍可调用公开固有方法。只通过 `let m = import!(lib);` 绑定模块时，可写 `m.Measure.measure(c)`，不会顺带开放 `c.measure()`。两个可见接口提供同名方法时，显式写接口名选择。导入顺序不决定优先级。

同一个接口对同一类型只能有一个实现。完整泛型模板与它覆盖的具体实现也不能同时存在，不根据 `restrict!` 条件猜测优先级。只有类型所属模块能为它实现内置的 `Copy` 或来自 `std.core.release` 的 `Release`。自定义接口即使也有 `release` 方法，也不会触发自动清理。

迁移旧代码时，把普通函数的 `x.foo(y)` 改成 `foo(x, y)`，或把函数移入对应的 `impl`。后续点调用接收上一步的结果，接收者只求值一次。用 `mut` 写回需要可写的绑定。

字段也可以直接接方法调用。`outer.sub.entry.bump(1)` 与 `(outer.sub.entry).bump(1)` 选中同一接收者，`mut` 写回原字段。按值接管 Move 子结构仍须先解构。点号左端是模块或类型时，按原有规则查找公开成员或关联函数，不会插入实例。

[连续移交示例](../../Tests/fixtures/calls-owned.ac)中，`package(start()).bump().bump().take()` 只创建一份堆数据。直接调用需要复合实参时，编译器会把调用产生的临时值绑定一次。按值传递交给被调函数，`ref` 借读的临时值在调用结束后清理。需要 `mut` 时请先写出可写绑定。

[临时实参示例](../../Tests/fixtures/call-temporaries.ac)在赋值、运算、其他实参和条件里调用 `next(n).code()`。实参从左到右求值，`pair(n, next(n).code())` 的第一个值取自 `next` 执行前。保存这个值不会解除原位置上的借用冲突。`while` 每次判断都重新求值，`continue` 回到判断处。已知目标的闭包也遵守相同规则。

[移交示例](../../Tests/fixtures/move-condition.ac)中的 `if insert(rows, row) != 1` 先把 `row` 交给 `insert`，再比较返回的行号。两个分支和汇合后的代码都不能再读 `row`。直接写 `match map.try_insert(key, value)` 也只求值一次。循环条件可以每轮创建并移交新值，不能反复移交同一个外层对象。

### 匿名函数

表达式里的 `fn` 省去函数名和等号，参数组和返回类型沿用具名函数的写法。

```accord
let f = fn x: i32 -> y: i32 -> () {};
f(40, 2);
f(40)(2);
```

这里有两个参数组，可以一次给齐，也可以分两次调用。写成 `fn (x: i32, y: i32) -> () {}` 时，两个参数属于同一组，必须一次给齐。类型可以来自外层泛型的 `T`。把匿名函数绑定到局部名字时，参数类型需要已经确定。

声明 `-> ()` 后，函数体可以留空，也可以用语句结束。若末尾写了无分号的表达式，编译器仍会检查返回类型，例如 `fn x: i32 -> () { x }` 会报 `TYPE`。

下面的闭包读取外层的 `offset`，同时把累加结果写回 `n`。

```accord
fn main = () -> i32 {
    let offset = 2;
    let n = 0;
    {
        let accumulate = fn x: i32 -> () {
            n = n + x + offset;
        };
        accumulate(19);
        accumulate(19);
    }
    n
}
```

每次调用都给 `n` 加上 21。离开内层块后读取 `n` 得到 42。如果在块内紧接着读取 `n`，会报 `CAPTURE_BUSY`，因为闭包仍独占这个绑定。

[双参闭包示例](../../examples/lambda.ac)展示了提前返回和自然结束时的资源清理。带资源或写回的闭包调用时要一次给齐剩余参数。独立调用语句可以直接调用这样的匿名函数，也可以把它写在首个实参位置。

```accord
fn apply = (op: (i32 -> (i32 -> ())), a: i32, b: i32) -> () {
    op(a, b);
}

fn main = () -> i32 {
    let total = 0;
    apply(fn x: i32 -> y: i32 -> () { total = x * y; }, 5, 8);
    (fn x: i32 -> y: i32 -> () { total = total + x + y; })(1, 1);
    total
}
```

第一条调用结束时，临时闭包归还 `total`。第二条调用可以再次捕获它，最终得到 42。同一条语句的其他实参不能再访问被独占的绑定。如果写回闭包位于后续实参中、嵌入更大的表达式，或调用还要移交外层资源，请先用 `let` 绑定闭包。

[捕获分析](../../Accord/Frontend/Lambdas.lean)按定义位置识别外层名字。只出现在赋值左侧的名字也会被捕获。闭包不能保存外层的 `ref` 形参或局部借用，否则报 `CAPTURE_REF`。需要借读时，可以给匿名函数声明形参，例如 `let f = fn x: ref Owned(i32) -> i32 { x.read() };`，调用 `f(n)` 时再传入对象。堆资源的移交与归还见[资源闭包](#捕获与归还)。

### 直接调用与自动归还

[原位修改](../../examples/bump.ac)使用 `a = bump(a);` 显式接收所有权。[替换与读取](../../examples/resource-calls.ac)使用 `renew(a);` 自动写回，再用 `sum(a, a)` 两次共享读取。调用点只写实参。`ref` 和 `mut` 可以修饰形参和[局部借用](#词法借用)，也能声明[单源借用出口](#单源借用出口)。它们不能修饰结构字段。

默认按值传入。可复制的值在函数内修改只影响副本，其余值即使在函数里只读也会移交。需要保留原绑定时，用 `ref` 借读或用 `mut` 独占并写回。后者可以改字段或换成完整的新实例，提前返回和返回 `Err` 也必须归还。

| 形参行为 | 公开摘要中的参数 | 调用后的责任 |
| --- | --- | --- |
| `x: i32` | `i32` | 按值复制，修改局部副本 |
| `x: ref i32` | `shared i32` | 只读 |
| `x: mut i32` | `update i32` | 修改写回实参绑定 |
| `x: ref Owned(i32)` | `shared Owned(i32)` | 调用者继续持有，允许重复实参 |
| `x: mut Owned(i32)` | `writeback Owned(i32)` | 调用者持有当前对象，允许更换实例 |
| `x: Owned(i32)` | `move Owned(i32)` | 原名失效，结果的接收者或被调者负责清理 |

普通表达式按从左到右的顺序求值，备齐后再交接实参。堆实参和写回目标须为已绑定的名字。同一对象同时共享和独占、重复独占均报 `ALIAS`。若一条返回路径交回形参、另一条移出，报 `BALANCE`。右侧刚移走目标时允许在本条赋值内写回。下一条语句不能再给已失效的名字赋值。

直接调用按形参模式检查实参。接管堆参数或返回堆对象的调用可直接用于绑定、赋值、返回或单独的调用语句。放在其他表达式内部时先用 `let` 接收。已知资源闭包的规则见[复合数据和资源闭包](#复合数据和资源闭包)。其他函数的部分应用沿用原规则。[形参契约](../../Accord/Frontend/Modes.lean)由声明确定并写入公开摘要。编译器为已知回调生成的内部环境形参仍按调用关系推导。改变模式会被 `--check-api` 视为签名变更。

### 词法借用

用 `let name: ref T = place;` 临时读一个已有的值，用 `let name: mut T = place;` 取得独占的写回权限。写出完整的类型。来源可以是变量或可见的字段。借用从绑定成功起延续到当前大括号结束。想早点交还，就像下面这样单独写一对大括号。

```accord
fn bump = counter: mut i32 -> i32 {
    {
        let n: mut i32 = counter;
        n = n + 1;
    }
    counter
}
```

按下标借用时，`[]` 选择位置，`ref` 或 `mut` 决定权限。下标是 `usize` 表达式，只求值一次。`Vec(T)` 按已构造的长度检查，定长整数数组按元素个数检查。

```accord
import std.collections.vec;

fn first = (rows: ref Vec(Vec(i32)), i: usize) -> i32 {
    let row: ref Vec(i32) = rows[i] else { return -1; };
    let x: ref i32 = row[0] else { return -2; };
    x
}
```

每个下标都必须跟一个 `else { ... };`。越界时还没有借出元素，失败分支可以访问宿主，但所有路径都必须通过 `return`、`break` 或 `continue` 离开。漏写或仍可落到后续语句时报告 `BOUNDS`。只有成功路径能使用新名字。当前只在这种绑定中接受下标，想拿一个独立的可复制值仍用 `v.get(i)`。

| 借用 | 作用域内能做什么 |
| --- | --- |
| `ref` | 可重复共享同一个宿主，也可把元素传给普通的 `ref` 形参。禁止写入、移交宿主或取得 `mut`。 |
| `mut` | 只能经借出的名字访问这个位置。按下标独占时整个宿主暂停使用，包括读长度、扩容和另借一个下标。内层向量可以自行扩容。 |

可以从借用中再借。独占再借期间，直接来源也要等内层块结束。[冲突示例](../../examples/invalid/loan-busy.ac)在最后一次使用元素后就给外层扩容，仍会报 `LOAN_BUSY`。普通返回值不能携带借用。不能把借用存入对象、捕获到闭包里或把原槽的所有者移走。可以返回读取到的普通值，例如上例的 `x`。

[嵌套向量示例](../../examples/lexical-loans.ac)先改一格，再给内层行扩容。`.try!()` 提前返回时，之前的修改仍然保留。[循环示例](../../Tests/fixtures/loan-control.ac)展示了跳转的区别。只退出内层循环时外层借用继续有效，跨过借用所在块才归还。

### 单源借用出口

函数可以指出调用者已有对象中的一个位置。从第一个显式运行期形参借出，同一签名的每条成功路径都要满足这个约定。`ref` 只能借出 `ref`，`mut` 只能借出 `mut`。其他形参只在调用期间借入。编译期类型参数和匿名函数捕获的环境不计入第一个形参。

```accord
import std.collections.vec;

fn cell = (rows: mut Vec(Vec(i32)), i: usize, j: usize) -> Option(mut i32) {
    let row: mut Vec(i32) = rows.at_mut(i).try!();
    row.at_mut(j)
}

fn bump = (rows: mut Vec(Vec(i32)), i: usize, j: usize) -> i32 {
    {
        let n: mut i32 = cell(rows, i, j) else { return -1; };
        n = n + 1;
    }
    let row: ref Vec(i32) = rows.at(i) else { return -2; };
    let saved: ref i32 = row.at(j) else { return -3; };
    saved
}
```

| 声明的出口 | 调用方如何接收 |
| --- | --- |
| `ref T`、`mut T` | 显式绑定，例如 `let x: ref T = select(obj);` |
| `Option(ref T)`、`Option(mut T)` | 立即匹配 `Some(x)` 和 `None`，或在绑定时处理缺失 |
| `Result(ref T, E)`、`Result(mut T, E)` | 立即匹配 `Ok(x)` 和 `Err(e)`，或在绑定时处理失败。错误载荷是普通值 |

只有标准库的 [Option](../../stdlib/core/option.ac) 和 [Result](../../stdlib/core/result.ac) 支持这些出口。带借用的签名不能用作泛型类型实参、字段、函数指针或嵌套载荷。普通的 `Option(T)` 和 `Result(T, E)` 仍是值。取副本可继续用 `Vec.get`，借读或独占元素用 `Vec.at` 和 `Vec.at_mut`。

宿主实参要用已绑定的名字或可见字段。成功时，`match` 只在成功臂内借用，`let` 借到所在块结束。显式写权限须与签名相同。失败臂可以立即修改宿主，例如[查不到就插入](../../Tests/fixtures/loan-hashmap.ac)。`else` 和 `.or_else!({ return -1; })` 的失败块必须退出，传播给调用者可用 [`.try!()`](#错误传播)。块内退出沿用词法借用的归还顺序。

可以返回首参本身、它的字段、借出的槽位，或通过同源调用继续选择。不能返回其他参数、临时值、捕获变量或局部副本。当前要求有静态可识别的成功路径，拒绝递归投影、未饱和调用和作为普通回调传递。借用出口不能导出为 C ABI。完整跨模块例子见[私有槽表](../../Tests/fixtures/loan-result/slots.ac)和[使用方](../../Tests/fixtures/loan-result/main.ac)。

## 布尔条件

`not` 取反，`and` 和 `or` 从左到右短路求值。操作数和结果都是 `Bool`。这三个词是关键字。宏仍写成 `name!(...)`，不等比较仍写成 `!=`。

```accord
fn is_digit = b: u8 -> Bool { b >= b'0' and b <= b'9' }

fn main = () -> i32 {
    let n: usize = 2;
    if n < 3 or n - 3 == 0 {
        if not is_digit(b'A') and is_digit(b'7') { return 42; }
    }
    0
}
```

比较先于 `not`，再依次是 `and`、`or`。`not x == y` 表示 `not (x == y)`。类型函数也可以写 `implements(T, Copy) and not equal(T, Bool)`。原有的 `and(a, b)`、`or(a, b)` 写法遵循相同的短路规则。

例子中 `n < 3` 为真，跳过可能下溢的减法。`and` 左侧为假时也跳过右侧。两侧都要通过静态检查。右侧可以创建并移交临时对象，不能只在一条可继续的路径中移交外层对象。见[求值次序、循环和资源回归](../../Tests/fixtures/short-circuit.ac)。

## 整数计算

[整数样例](../../examples/integers.ac)可以直接用 `lake env lean --run Main.lean --trace examples/integers.ac` 执行。下列片段分别展示转换和加法如何报告越界。

```accord
let x: u16 = 297;
let r = as_overflow(u8, x);     // r.value 为 u8 的 41，r.overflow 为 true
let s = add_overflow(r.value, 215);  // s.value 为 0，s.overflow 为 true
```

- `as_overflow(T, x)` 将源表达式 `x` 的值转换到目标整数类型 `T`。`x` 保留原类型，降级后没有类型实参。先绑定结果，再通过 `.value` 和 `.overflow` 读取。这个临时结果类型目前不能写在源码签名里。
- 支持[九种整数](../architecture/integers.md#类型在绑定处确定)。CLI 的默认整数为 `i32`，`usize` 采用运行 Lean 的宿主字长。Lean 的 `checkSource`、`runSource` 和 `Api.snapshot` 接受 `target` 参数。例如 `(target := {defaultInt := .i64, wordSize := .bits32})`。摘要保留类型名，不编码目标配置。
- 同类型整数可直接调用 `add`、`sub`、`mul`、`div`、`mod`、`eq`、`ne`、`lt`、`le`、`gt` 和 `ge`。已有的 `+ - * / %` 和比较符号仍可用。默认运算检查溢出，除法向零截断。除零、最小有符号整数除以 −1 或对 −1 取余均报错。`Bool` 之间可以用 `==` 和 `!=` 比较。
- 显式加法策略有 `wrapping_add`、`saturating_add` 和 `add_overflow`。这些内建调用须一次传齐参数。同名用户函数、局部名称和构造器优先，用户定义的 `add` 仍可按签名部分应用。显式导入[标准库](#标准库)后，`checked_add` 可将 i32 加法的溢出交给调用者处理。
- `main` 返回 `i32`。未标注类型的整数堆分配默认得到 `Owned(i32)`。整数类型之间不做隐式转换，包括扩宽。
- [字节字面量](string.md#字节字面量)如 `b'A'`、`b'\n'`、`b'\xFF'` 的类型固定为 `u8`。

## Copy 和堆对象

[`f64`](../../Tests/fixtures/f64.ac) 支持四则运算和比较。除以零按浮点规则产生无穷或 NaN。`i64_to_f64` 可能舍入，`f64_to_i64` 向零截断并检查范围。用 `f64_is_finite` 判断有限性。`f64_to_bits` 和 `f64_from_bits` 在浮点与 `u64` 之间原样转移位串。

```accord
struct NodeId { index: i32, generation: i32 }
struct Edge { from: NodeId, to: NodeId }

impl Copy for NodeId {}
impl Copy for Edge {}
```

`struct` 只列字段。旧写法 `struct Point: Copy` 需改为单独的 `impl Copy for Point {}`。内置接口 `Copy` 没有方法，不能重定义。整数、`Bool` 和 `()` 默认满足它。

[条件实现示例](../../examples/interfaces.ac)用 `impl Copy for Pair(T) restrict!(Copy, T) {}` 让整数对可以复制，持有堆对象的对仍按 Move 交接。函数也可写 `restrict!(Copy, T)`。导入 `std.core.eq` 后，可以用 `equal(a, b)` 比较同类型整数或布尔值，也可以为自己的类型实现 `Eq`。泛型实现头沿用声明中的全部形参，条件写在实现上，不能与具体实现重叠。见[不满足 Copy 要求的反例](../../examples/invalid/copy-required.ac)。

按声明顺序构造，如 `let u = NodeId(20, 1);`。可写 `Edge(u, u)`，随后仍可读 `u.index`。检查器核对每个嵌套字段，拒绝借 Copy 复制堆所有权、未标记结构或按值递归。没有声明 Copy 的普通值结构在局部绑定时仍然移交。资源字段可用于 Move 结构，函数字段暂不支持。原型保留 `write` 用作堆写入方法。纯值结构按值传入时同样由 `Copy` 决定是否保留原绑定。

在 `match` 的 `Some(x)` 分支中，`x.count = 42;` 写回当前载荷。若先写 `let y = x;`，对 `Copy` 值的后续修改只影响副本 `y`。字段写回先求右值，再保留其他字段的最新值。这条规则同样适用于 Move 结构中的 Copy 字段。见[嵌套字段写回](../../Tests/fixtures/copy-fields.ac)。

`Owned(T)` 表示对一个间接存储的 T 的唯一所有权。分配入口决定存储来源。旧源码中的 `Heap` 类型构造器已更名为 `Owned`，分配用 `heap.new` 或 `heap.try_new`，复制用 `clone`。公开 API 摘要也使用新拼写，迁移时需要重新导出。

`let a = heap.new(7);` 创建 `Owned(i32)`，通过 `a.read()` 和 `a.write(expr);` 访问。`let b = a;` 移交堆对象。内层顺序块可以改写、替换或移交外层对象。移交后，原绑定在块外仍不可用。

### 分配与初始化

[预置标准库](../../stdlib/core/prelude.ac)提供 `Owned(T)`，沿用 `heap.new` 的程序无需导入。要选择分配器并处理失败，可写成下面这样。

```accord
import std.memory.owned;

fn main = () -> i32 {
    let r = heap.try_new(42);
    match r {
        Ok(item) => { return item.read(); }
        Err(_) => { return -1; }
    }
}
```

- `heap.try_new(value)` 选择默认堆，`pool.try_new(value)` 选择绑定到 `pool` 的分配器。两者从初值推导载荷类型，返回 `Result(Owned(T), AllocError)`。也可以用 `try_new(T, allocator, value)` 显式指定类型。整数、`Bool` 和非空的扁平 `Copy` 结构可用，结构中的字段须为整数或 `Bool`。见[分配 Point](../../examples/allocator.ac)。支持 `.read()`、`.write`、移交和显式 `clone`。
- `Buffer` 是编译器内建的不透明资源类型。需要原始存储时，导入 `std.memory.alloc`，用 `let l = Layout(32, 8);` 和 `let r = allocate(allocator, l);` 得到 `Result(Buffer, AllocError)`。大小按字节计且须为正，对齐须为 2 的幂。错误变体为 `InvalidLayout` 和 `OutOfMemory`。
- 成功分支里，`buffer_size(block)` 和 `buffer_align(block)` 返回 `usize`。`buffer_byte(block, i)` 在边界内读出新块的零字节。`Buffer` 不支持直接读写类型值或克隆。用 `let item: Owned(i32) = init_buffer(block, 42);` 在同一槽完成初始化，旧名立即失效。直接初始化会检查实际布局，建议优先用能返回错误的 `try_new`。
- 选择 Arena 时，只需导入 `std.memory.arena`。用 `match Arena.try_new(8)` 申请 8 字节的池，匹配到 `Ok(pool)` 后可用 `pool.try_new(42)` 在池内构造对象。`Arena` 是类型名，`pool` 是分配器实例，实例也可以命名为 `arena`。见[混合分配示例](../../examples/try-new-result.ac)。同一实例按对齐顺序分配，失败不推进游标。退出时先清理子对象，整块空间在 Arena 退出时收回。配额分别计入后备块和每个活子块。
- 作用域内可以移动 Arena 或其子对象。要把局部 Arena 分配的值交给调用方，须一同返回原 Arena。若使用调用者提供的 Arena，可以单独返回子对象。见[父子一同返回](../../examples/arena.ac)和[子对象单独逃逸的反例](../../examples/invalid/arena-escape.ac)。

### 动态向量

导入 [std.collections.vec](../../stdlib/collections/vec.ac) 后，创建向量时写明元素类型。其余操作从向量推导元素类型，例如弹出末尾元素只需写 `vec.pop(v)`。元素支持整数、`Bool`、非空 `Copy` 结构、独占标量和下文所列的复合所有者。下列调用以 [Vec(i32)](../../examples/vec.ac) 为例。

`Copy` 结构的字段可以是标量、定长整数数组或其他非空 `Copy` 结构，不能按值递归。[嵌套记录](../../Tests/fixtures/vec-copy-nested.ac)中的 `Delta` 大小为 12 字节，按 4 字节对齐。在它前后各加一个 `u8` 字段后，`Revision` 的元素步长为 20 字节。`get` 返回独立副本，`at_mut` 可以原位修改内层字段。`repr(C)` 的字段限制保持不变。

| 调用 | 结果 |
| --- | --- |
| `Vec.try_new(i32, 1)` | 申请一个元素的容量，返回 `Result(Vec(i32), AllocError)`。容量为零或总字节数超过 `usize` 时返回 `InvalidLayout`。 |
| `Vec.max_capacity(i32)` | 按元素步长计算可表示的最大元素数。可用内存还会限制实际分配。 |
| `v.try_reserve(n)` | 至少保留 n 个元素的总容量，返回 `Ok(实际容量)`。不缩容。布局越界或分配失败时原向量不变。 |
| `vec.try_push(v, x)` | 成功返回追加后的长度 `Ok(len)`，新元素的下标为 `len - 1`。扩容失败返回 `Err(OutOfMemory)`，原有元素和容量不变。 |
| `v.try_extend_from(src, start, stop)` | 从另一同类型向量追加 `[start, stop)` 的 `Copy` 元素。返回新总长度 `Ok(len)`。区间非法或总长度超出布局上限返回 `Err(InvalidLayout)`，扩容失败返回 `Err(OutOfMemory)`。失败时内容、长度和容量不变。 |
| `v.copy_within(start, stop, dest)` | 从 `[start, stop)` 复制 `Copy` 元素，覆盖从 `dest` 开始的等长区间。允许重叠，不改变长度或容量。两段都在已构造范围内时返回 `true`，否则返回 `false` 并保留原内容。 |
| `vec.len(v)`、`vec.capacity(v)` | 读取已构造元素数和可容纳的元素数，单位都是元素。 |
| `vec.get(v, i)` | 返回 `Some(x)` 或 `None`。只支持可复制的元素，下标须小于长度。 |
| `v.at(i)`、`v.at_mut(i)` | [单源借用出口](#单源借用出口)。`Option(ref T)` 借读，`Option(mut T)` 独占，越界返回 `None`。适用于可复制元素和受支持的 Move 元素。 |
| `vec.set(v, i, x)` | 只允许覆写 Copy 元素。下标小于长度时写入并返回 `true`，否则返回 `false`，不增加长度。 |
| `v.update(i, f)` | 要求 `T` 实现 `Copy`。把当前位置的副本传给 `f: (T -> T)` 一次，将返回值写回原位并返回 `true`。越界返回 `false`，跳过回调。 |
| `let x: ref T = v[i] else { ... };`、`let x: mut T = v[i] else { ... };` | [在当前块内借用](#词法借用)，适用于可复制元素和受支持的 Move 元素。 |
| `vec.pop(v)` | 移出最后一个元素并写回长度，空向量返回 `None`。 |
| `v.truncate(n)` | 从末尾依次移除并清理多出的元素。保留前 `min(n, v.len())` 项，不缩容。返回 `()`。 |
| `v.clear()` | 等同于 `v.truncate(0)`，清空后可以复用容量。[回归](../../Tests/fixtures/vec-truncate.ac)涵盖字节、嵌套向量和独占对象。 |
| `v.swap_remove(i)` | 移出第 i 项，用末项补位，返回 `Some(原值)`。不分配，不保序。越界返回 `None`，向量保持原样。 |
| `v.try_replace(i, x)` 或 `vec.try_replace(v, i, x)`，兼容 `vec.replace(v, i, x)` | 接管新值并用 `Ok` 交回旧值。越界返回 `Err(InvalidLayout)`，封箱失败返回 `Err(OutOfMemory)`，两种失败都保留原向量并清理传入值。 |

对同一行连续修改时，`get` 返回的旧副本可能覆盖较新的字段。[局部更新示例](../../Tests/fixtures/vec-update.ac)先改链头，再写 `rows.update(0, fn r: Row -> Row { r.count = r.count + delta; r })`。第二次调用读取最新记录，保留刚修改的链头。向量的长度与容量不变。

两个[区间复制操作](../../Tests/fixtures/vec-ranges.ac)都以元素为单位，允许在长度处指定空区间。追加时源与目标不能是同一个向量，即使区间为空也会报 `ALIAS`。同一向量内有重叠时，`copy_within` 的效果等同先取一份快照再覆盖，实际按方向复制，无需额外分配。

[复合所有者](../../Tests/fixtures/vec-document.ac)可以包含多个向量，也可以用枚举包裹。每个这样的 Move 元素用一个独占槽封箱，支持移入、弹出和替换，仍不能用 `get`、`set` 或 `update` 复制。带自定义 `Release` 的复合载荷暂不允许封箱。详见[复合元素的存储与清理](../../Tests/Checks/CheckVecRecords.lean)。

[独占元素](../../examples/vec-owned.ac)使用 `vec.try_push(v, x)`。调用接管 `x`，扩容失败也会清理本次传入的对象。需要取走对象时用 `vec.pop(v)`。`get` 不能复制所有权。向量退出时只清理仍留在其中的对象。

本版使用默认堆。向量内部字段、构造和解构仅向库实现开放，用户可整体移交。[扩容](../../stdlib/collections/vec.ac)通常把容量翻倍，接近上限时只扩到可表示的最大元素数。新块分配成功后才移交原有元素。

### 嵌套所有权

```accord
struct Audio { volume: i32, samples: Owned(i32) }

fn main = () -> i32 {
    let samples = heap.new(35);
    let audio = Audio(7, samples);
    let box = heap.new(audio);
    let moved = box;
    let Audio(volume, data) = moved;
    add(volume, data.read())
}
```

`heap.new(audio)` 消费已绑定的初值，`samples` 随整棵树移交。[标准库示例](../../examples/owned-audio.ac)使用 `heap.try_new(audio)`，失败时自动清理已移入的初值。`match heap.try_new(audio)` 也按此规则处理。两条错误路径都不能继续访问旧名。

`let Audio(volume, data) = moved;` 整体解构对象，移出字段并回收空壳，之后可以独立使用 `data`。不解构时，作用域按子先父后清理整棵树。不能以 `.read()`、`.write` 或按槽 `clone` 复制含有所有权的结构。外部句柄、任务、外部扩展 `rc.pool` 的 `Strong` 和原始 `Buffer` 不支持作为打包的直接资源字段。

[递归节点](../../examples/owned-list.ac)使用 `Option(Owned(Node))` 保存后继。每个节点占一份堆配额。`None` 不占用后继槽。解构只移出一层，离开作用域时由显式工作表清理剩余节点。用户编写的递归函数仍受解释器调用深度限制。

### 泛型数据和构造

```accord
import std.core.option;
import std.core.result;

struct Pair(T) { a: T, b: T }

fn main = () -> i32 {
    let pair: Pair(Option(i32)) = Pair(None, Some(42));
    let Pair(_, value) = pair;
    let r: Result(Option(i32), Bool) = Ok(value);
    match r {
        Ok(item) => {
            match item { Some(n) => { return n; } None => { return 0; } }
        }
        Err(_) => { return -1; }
    }
}
```

类型声明 `struct Pair(T)` 和 `enum Option(T)` 把类型参数写在名字后。应用时按声明顺序给出实参，嵌套时每层都有自己的括号，如 `Pair(Option(i32))`。已知绑定或返回类型时可写短变体名。无目标类型时用 `let a = Option.Some(42);`。仅写 `let a = Some(42);` 缺少枚举归属，`let r = Result.Ok(42);` 缺少错误类型。此处 `Ok(42)` 只提供成功类型，须用标注等上下文给出错误类型。

数据特化复用具体类型，数量也受 `--l2-instances` 限制，与函数实例分别计数。`--api` 会显示具体身份和布局，例如 `Option[i32]`。`struct Node(T) { next: Option(Owned(Node(T))) }` 允许间接递归，构造示例见[嵌套所有权](#嵌套所有权)。

### 复合数据和资源闭包

[Pair 示例](../../examples/pair.ac)把两个堆对象移入字段，再把整个值移交给 q。读取可写 `q.left.read()` 或把字段传给共享形参。要取走字段，写 `let Pair(x, _) = q;`，下划线对应的字段由当前作用域清理。原绑定 q 随整体解构失效。允许 `q.left = normalize(q.left);` 在同一条语句内归还字段，禁止先把左边取走、下一条语句才补回。复合形参需整体移交或保持完整，直接调用须传齐参数，含资源的实参通常先绑定到名字。在 `impl` 内声明后可使用[方法调用](#方法调用)。

```accord
enum Outcome { Ok(Owned(i32)), Err(Owned(i32)), Empty }

fn main = () -> i32 {
    let r: Outcome = Ok(heap.new(42));
    match r {
        Ok(x) => { return x.read(); }
        Err(_) => { return 1; }
        Empty => { return 0; }
    }
}
```

变体名在各自枚举内唯一。每个变体带零个或一个载荷。对 `Option(())`，`None` 没有参数，`Some(())` 有一个单位值参数，模式写 `None` 和 `Some(x)` 或 `Some(_)`。`Some(_)` 只忽略这一个载荷。按名字匹配并覆盖所有变体，臂内通过模式绑定访问载荷。只读或原位写回允许再次匹配。任一臂移走载荷时，整个匹配接管 r，其他路径也不能再用 r。只有激活变体实际持有堆对象。

#### 匹配调用与绑定

`match f(x) { ... }` 对调用求值一次，等价于在局部块里先绑定结果再匹配。也可以直接匹配已有的名字。

两臂枚举还有一种绑定写法。第一臂原样交付载荷，第二臂从当前函数提前返回。下面的函数在输入为空时直接返回 `None`。

```accord
import std.core.option;

fn keep = input: Option(i32) -> Option(i32) {
    let x = match input { Some(v) => v, None => { return None; } };
    Some(x)
}
```

两臂必须覆盖不同的变体。第二臂也可以写成 `Stop(e) => { return Early(e); }`，两个构造器的载荷类型必须一致。可以跨枚举转交，见[自定义模板](../../Tests/fixtures/match-binding.ac)。如果使用枚举前缀，三处变体须用同一个前缀。绑定位置只支持这种原样转交。更复杂的控制流用普通 `match` 语句。

#### 错误传播

`try!(source)` 与 `source.try!()` 使用同一个[预置模板](../../stdlib/core/propagation.ac)，内部调用 `or_else!`。对于标准库 `Result`，其效果等价于下面的绑定。

```accord
let x = match source {
    Result.Ok(item) => item,
    Result.Err(error) => { return Result.Err(error); }
};
```

[逐项绑定](../../examples/try-bind.ac)写成 `let x = source.try!();` 或 `let x: T = f(arg).try!();`。右侧提供标准库的 `Result(T, E)`，函数须返回 `Result(U, E)`。右侧只求值一次。`Ok` 把载荷绑定到当前作用域，后续语句遵守普通 `let` 的重名和移动规则。`Err` 将错误载荷交给调用者，按提前返回清理局部资源。要转换错误类型或自行恢复时使用 `match`。

标准库 `Option` 也可以用 `.try!()`，缺失时将 `None` 返回给同样返回 `Option` 的函数。无参数的 `.or_else!()` 效果相同。两种简写各展开两次模板。要自定失败行为，可以用 `let x = source.or_else!({ return -1; });` 或 `let x = source else { return -1; };`。失败块不绑定错误载荷，需要读取它时用 `match`。

若成功类型是 `()`，可将带 `.try!()` 的调用单独写成一条语句。例如[格式化](format.md)中的 `display(n, bytes).try!();` 在写入成功后继续执行，失败时返回 `Err(e)`。成功值为整数等其他类型时仍须绑定。传播写在语句末尾，嵌套表达式要先提取为局部绑定。

[更新字段](../../examples/update.ac)时，函数用 `mut` 归还字段，返回的 `Result` 只报告操作结果。调用者可以继续使用该字段。

```accord
fn normalize_left = (q: mut Pair, fail: Bool) -> Result(i32, i32) {
    normalize(q.left, fail).try!();
    Ok(q.left.read())
}
```

`normalize` 的每个返回出口都要交还 `x: mut Owned(i32)`。返回 `Err` 前已经完成的写入仍然有效。旧写法 `q.left = normalize(q.left, fail).try!();` 会报 `RESULT`。若要用新值替换字段，先用 `let` 取得成功值，再赋值。若调用会接管旧字段，必须自行确保两条路径的所有权都完整。

#### 捕获与归还

[闭包示例](../../examples/capture.ac)用 `let f = step(a);` 捕获堆对象。这里 `step` 的首参为 `mut Owned(i32)`。每次调用先写回环境，离开作用域时再按绑定编号归还给 `a`。未调用、局部换名和提前退出也遵守此规则。归还前读写 `a` 报 `CAPTURE_BUSY`，返回该闭包报 `CAPTURE_ESCAPE`。[捕获 ref](../../examples/invalid/capture-ref.ac) 报 `CAPTURE_REF`，可以给齐实参立即调用。按值捕获的资源在调用时被接管，重复调用报 `MOVED`。已知接收函数可以特化一个这样的回调。部分应用必须停在参数组边界，堆参数须在捕获时给齐。暂不支持把资源闭包作为返回值、存入字段或交给未知目标。只含标量的 Move 结构按值捕获后可直接调用一次，暂不支持把这种闭包交给高阶函数。

[展开器](../../Accord/Frontend/Expand.lean)为叶子生成源码无法拼写的内部名。标签和普通值参与计算，E 检查各叶子的资源投影。未激活的堆位置只保留形状，移交、克隆和清理均不创建真实对象。轨迹里 `#` 后的编号可随程序变化。展开有规模限制，每遍最多生成 65536 个内部名和 256 个不同的回调特化。递归转发同一回调复用已登记的过程，捕获对象由各次调用传入。

### 控制流与清理

[组合样例](../../examples/control-flow.ac)在同一个循环中使用整体替换、`continue;` 和 `break;`，最后移交当前对象并提前返回。每条跳转只清理它实际退出的作用域。

| 出口 | 清理后的目标 |
| --- | --- |
| 块正常结束 | 同层后续语句。分支中只有继续执行的路径参与汇合 |
| 循环体正常结束或 `continue;` | 最近一层循环的条件，重新求值 |
| `break;` | 最近一层循环之后，跳过条件 |
| `return expr;` | 先求值再清理到函数边界，交给调用者 |

顺序块结束时先归还借用、清理局部对象，再接着使用剩余的外层绑定。下例中，`b` 在内层块结束时释放堆对象，函数退出时不会重复释放。如果把最后的 `42` 改成 `a.read()`，会在读取处报 `MOVED`。

```accord
fn main = () -> i32 {
    let a = heap.new(7);
    { let b = a; }
    42
}
```

`if`、`match` 和分配分支只比较能走到公共后段的路径。它们必须移交同一组外层绑定，顺序可以不同。一边移交、另一边保留会报 `SCOPE`，即使后面没有再读。某一臂提前返回时，只沿另一臂继续。见[借用后移交消息的示例](../../Tests/fixtures/scope-transfer.ac)，借用成功时消息交给 `deliver`，失败时 `route` 自己清理并返回。

循环可能执行零轮，正常回边、`continue` 和 `break` 都必须保留循环入口的外层绑定。允许替换原绑定里的对象，同名新声明无法顶替原绑定。即使分支恒假也检查内部跳转。循环外使用 `break` 或 `continue` 报 `LOOP`，同一块中无路径到达的后续语句报 `UNREACHABLE`。

### 自动清理

若结构体只需递归清理字段，保持默认行为即可。需要在关闭设备前停止播放，或将缓冲区交还给外部库时，导入 `std.core.release` 并实现 `Release`。下面截取自 [Audio 示例](../../examples/release.ac)，其中 `handoff` 接管一个缓冲区。

```accord
impl Release for Audio {
    fn release = self: Audio -> () {
        let Audio(volume, samples, scratch) = self;
        if volume == 0 { return (); }
        handoff(samples);
        ()
    }
}
```

- 整体移动时，清理义务随值移交。作用域退出、丢弃调用结果或替换旧值时，编译器为仍持有的对象调用一次方法。枚举只触发当前变体的清理。
- 方法接管完整对象，可以在内部解构。提前返回时两个缓冲区都由编译器清理。执行 `handoff` 后，只剩 `scratch` 需要清理。方法调用的外部契约和能力会传给调用者。
- 禁止手动调用、在方法外解构该对象、在方法内再次移交或整体替换正在清理的对象。读取字段仍然允许。
- 上面这种自行处理字段的方法要求具体结构体含资源字段且未实现 `Copy`。支持具体的泛型实例，暂不支持对所有类型参数统一实现。字段可以是 `Owned(T)`，但实现了自定义清理的结构体暂不能再作为 `Owned` 的载荷。

### 把凭证归还给发行者

有些凭证只存编号，退出作用域时需要修改发行池的状态。下面的例子通过 `parent!` 找回这个池。

```accord
import std.core.release;

struct Pool { count: i32 }
struct Ticket { id: i32 }

fn issue = p: mut Pool -> Ticket parent!(p) {
    p.count = p.count + 1;
    Ticket(7)
}

fn give_back = (p: mut Pool, h: Ticket) -> () {
    p.count = p.count - 1;
    ()
}

impl Release for Ticket {
    fn release = self: Ticket -> () { parent.give_back(self); }
}

fn main = () -> i32 {
    let p = Pool(0);
    { let original = issue(p); let moved = original; }
    p.count
}
```

运行结果为 0。`parent!(p)` 指定本次调用的可写父参数。`parent.give_back(self)` 指定清理时调用的普通函数。例中的内层块只补一次 `give_back(p, moved)`。父对象和凭证都可以换名，编译器跟踪具体绑定，凭证中无需保存父指针。处理计数、校验编号和决定何时销毁载荷仍由库负责。

- `parent` 只在上述直接委托中表示归还目标。接收函数与实现位于同一模块，签名为 `(mut 父类型, Self) -> ()`。父类型和凭证都是不可隐式复制的结构体。凭证允许仅含标量字段，不能用 `clone` 复制。
- 发行函数可以直接返回凭证，或返回恰有一个变体直接携带凭证的枚举。只清理活动变体。丢弃结果、替换凭证、退出块、提前返回和循环跳转均会处理离开作用域的凭证。返回表达式先求值。
- 本版要求能确定唯一来源和一个可写的父绑定。归还前可更新父对象的字段，不能整体替换该对象。请单独绑定发行结果，用 `match` 分支。任意嵌套容器、闭包捕获、不同父对象在分支后合并，以及持有凭证期间的 `.try!()` 暂不支持。
- [前端](../../Accord/Frontend/Parent.lean)在字段展开前插入调用，随后进入普通权限与资源检查。解释器和 C11 后端执行相同的调用，无需运行时父表。早期的 [ScopedRelease 实验](../../Accord/Interpreter/ScopedRelease.lean)仍可单独运行。

### 绑定与整体替换

[绑定样例](../../examples/bindings.ac)把第一个 a 交给 b，再用 `let a` 声明另一个对象。后一次声明在轨迹中显示为 `a@4:9`。同层仍存活的同名声明报 `DUPLICATE`。内层声明的初值在原环境中求出，声明后只查找最近的同名绑定。即使该绑定已移交，也要等到块结束才重新看见外层名字。

| 写法 | 运行行为 |
| --- | --- |
| `a.write(35);` | 写入现有对象，保留原槽。`a.write` 和 `a.read` 不带括号时可以是字段。 |
| `a = heap.new(35);` | 先创建 `#new`，把旧对象移给 `#old`，写回 a 后立即清理 `#old`。 |
| `a = b;` | 按类型复制值或移交 b。目标 a 必须仍然可用且类型相符。 |
| `let b = replace(a, clone(a));` | 克隆一次，把原对象交给 b，再把副本移给 a。两个对象分别清理。 |

`let b = replace(a, expr);` 在同一条语句内换入新值，并把旧值交给 b。若先写 `let b = a;` 移走独占对象，下一条语句就不能再给失效的 a 赋值。用户定义的同名函数、构造器或局部名字优先。独占对象的 `replace(a, a)` 无法同时交还两个所有者，报 `MOVED`。跨调用的写回遵循[直接调用规则](#直接调用与自动归还)。

[自赋值样例](../../examples/self-move.ac)中，合法的同层 `let a = a;` 移交和 `a = a;` 分别产生 `SELF_MOVE` 和 `SELF_ASSIGN` 警告。检查与运行时警告写入标准错误，允许继续执行。[遮蔽反例](../../examples/invalid/shadow-moved.ac)则在检查时报告访问、声明和移交三处位置。

### 隐式复制与显式克隆

[示例](../../examples/clone.ac)先隐式复制整数，再克隆堆对象。用 `impl Copy for T {}` 声明结构体可隐式复制。显式克隆可用于绑定、赋值和 `replace` 的新值，参数为已有局部名字。

- `let y = x;` 对基本值和实现了 `Copy` 的结构体隐式复制，其余结构体和堆对象默认移交。
- `let y = clone(x);` 对普通值和当前支持的纯值结构保留源值，即使结构体没有声明 Copy。这个操作不产生堆分配，也不会给公开契约增加 Alloc。
- `let b = clone(a);` 深拷贝标量或扁平 Copy 载荷的 `Owned(T)`。读出 a 的内容并在默认堆上创建独立对象，两个对象分别清理。结构体和枚举的整体克隆沿字段递归。`Owned` 叶子各自分配。[外部计数池](../../stdlib/README.md#外部扩展)的 `Strong` 不能用 `clone` 复制。要增加一份强句柄，显式调用 `pool.share(first)`。
- 小写 `copy` 可用作普通标识符。浅复制写成 `let b = a;`，明确要保留原值时可用 `let b = clone(a);`。旧的 `heap.clone(a)` 已移除。若载荷支持独立读出，也可显式写 `heap.new(a.read())`。

## 分配失败

`heap.new` 和堆深拷贝遇到分配失败终止解释并报告 `OOM`。需要恢复时，可以直接匹配 `heap.try_new` 的结果，也可以先绑定结果。[示例](../../examples/try-new.ac)先求值一次初值，仅在 Ok 分支创建局部所有者。Err 分支没有该对象的清理义务。

```sh
lake env lean --run Main.lean --heap-limit 1 examples/try-new.ac
lake env lean --run Main.lean --heap-limit 0 examples/try-new.ac
lake env lean --run Main.lean --heap-limit 0 examples/move.ac
```

上述命令依次输出 42、-1、OOM。参数限制所有活跃调用帧合计可同时持有的对象数，释放后归还配额，移交不改变配额。省略时不限。此处模拟资源耗尽，不拦截宿主进程的实际内存故障。`heap.try_new` 需要 `import std.memory.owned;`，也可以通过 `std.memory.arena` 间接导入。直接匹配、先绑定、忽略错误值或交换匹配臂的顺序都沿用同一个 `Result` 接口。通过接口选择分配器见[分配与初始化](#分配与初始化)。

## 进程与字节 I/O

导入 `std.platform.process` 或 `std.platform.io` 后，原生入口在正常清理后把 `main` 的 i32 交给操作系统。默认程序仍打印计算结果并退出 0。用 `--allow IO --native FILE.ac -- ARG...` 透传参数，或用 `--allow IO --build OUTPUT FILE.ac` 生成独立程序。平台函数随编译器提供，调用前仍检查授权，`--trust` 可查看实际用到的外部契约。参考解释器不模拟真实输入，执行到这些调用会报告 `UNBOUND_FFI`。

常规用法见[命令行示例](../Quickstart.md#接真实输入)。[标准库接口](../../stdlib/platform/io.ac)和[平台实现](../../Accord/Backend/C11/Process.h)有以下约定。

- `io.arg(i)` 从 0 开始读取用户参数，结果不含字符串结束符。`io.open(bytes, start, stop)` 以半开区间 `[start, stop)` 指定路径，拒绝空路径和内嵌 NUL。逐字节读取用 0 至 255 表示数据、−1 表示结束、−2 表示错误。见[读取与路径测试](../../Tests/Checks/CheckProcess.lean)。
- [`io.read_some(file, bytes)`](platform87.md#分块读取文件) 向已有向量追加最多 1024 字节，返回本次追加量。`Ok(0)` 表示结束。`io.read_all(file)` 从当前位置读到文件末尾。两者都保留句柄。
- `io.create` 成功时会截断已有文件，`io.create_new` 要求目标尚不存在。`io.open_append` 保留原有内容，多块追加不保证原子性。`io.write_file` 先检查整个区间，再分块写入，报错时可能已写入部分数据。
- `io.sync` 同步文件并保留句柄。`io.close` 即使失败也会消耗句柄。提前退出时的隐式关闭不返回错误。需要确认写入结果时，请按[文件发布示例](../../Tests/fixtures/file-commit.ac)显式同步、关闭，再用 `io.replace` 替换同目录下的另一文件。目录部分按路径字节比较，不解析别名，也不保证突然断电后的目录持久性。见[文件操作测试](../../Tests/Checks/CheckFileIO.lean)。

## 从 C 调用 Accord

对含有具体 `pub fn` 的源码执行 `--emit-header FILE.ac` 和 `--emit-lib FILE.ac`。两条命令分别将 C11 头文件和库源码写到标准输出。库可以没有 `main`，任一公开入口不符合导出要求时，两条命令都会报告错误，标准输出为空。

整数和可复制的平坦 `repr(C)` 结构体可按值传入。用 `ref` 读取 C 调用方提供的对象，用 `mut` 在正常返回时写回。调用时对象必须有效且完整初始化。导出层会检查空指针、对齐和涉及写入的参数重叠。详见[导出检查](../../Accord/Backend/C11Export.lean)和[C 调用方测试](../../Tests/Checks/CheckLibrary.lean)。

字节缓冲区使用 [`std.platform.bytes`](../../stdlib/platform/bytes.ac) 的 `ref ByteView` 或 `mut ByteView`。它们直接访问调用方存储，写入立即生效。同步的子区间回调需要 `--allow ByteVisit`。有效存储、线程同步和回调不保留指针由宿主保证。见[Accord 导出示例](../../Tests/fixtures/export-bytes.ac)和[C 调用示例](../../Tests/fixtures/export-bytes.c)。

库内任务需要 `--allow Thread`。要调用普通的可信 C 适配器，另加 `--export-host` 和所需的 `--allow` 授权，由调用方链接头文件声明的实现。见[任务与回调示例](../../Tests/fixtures/export-hosted.ac)及其[C 调用方](../../Tests/fixtures/export-hosted.c)。无宿主的整数和同步字节借用子集选用 [`--freestanding`](../../Tests/Checks/CheckFreestanding.lean)，不支持任务或外部回调。

## 原生外部调用

Windows x64 可用[标准库适配器](../../stdlib/hosts/windows.c)接入[回环网络](../../Tests/fixtures/platform-net.ac)与[目录枚举](../../Tests/fixtures/platform-dir.ac)，需分别授权 `Net` 与 `IO`。原生运行时在模式前加上 `--host stdlib/hosts/windows.c`。在 x64 Developer PowerShell 7.4 或更高版本中运行 [`./CheckPlatform.ps1`](../../Tests/Checks/CheckPlatform.ps1) 可核对这两条路径。

`--host FILE.c` 只用于 `--emit-c`、`--native` 和 `--build`，放在模式之前。先检查 Accord 程序和 `--allow` 授权，再读取指定的 C 文件，把它接在生成的 C 原型与程序之后。每次只接受一个适配器。没有可达外部调用时省略该选项。

```powershell
lake exe accord --allow Audio --host examples/hosts/memory.c --native examples/ffi-device.ac
lake exe accord --allow Audio --host examples/hosts/serial.c --native examples/ffi-serial.ac
```

两例都输出 42，适配器的调用记录写到标准错误。缺少适配器时生成器拒绝外部调用。缺符号或 C 类型不匹配由编译器和链接器诊断。只传入可信的 C 文件。适配器没有沙箱，Accord 无法检查其是否遵守共享、移交与回调的约定。见[绑定实现](../../Accord/Backend/C11Host.lean)和[原生调用测试](../../Tests/Checks/CheckHost.lean)。

## 外部契约与模拟执行

[设备示例](../../examples/ffi-device.ac)可以用下面的命令查看依赖、检查授权并模拟执行。工作目录为仓库根目录。

```powershell
lake env lean --run Main.lean --trust examples/ffi-device.ac
lake env lean --run Main.lean --allow Audio --check examples/ffi-device.ac
lake env lean --run Main.lean --allow Audio --trace examples/ffi-device.ac
```

```accord
extern "C" capability struct Device { release close_device; }
extern "C" fn audio_open: () -> Device with Audio mock open 41;
extern "C" fn close_device: (move Device) -> () with Audio mock release;
extern "C" fn level: (shared Device) -> i32 with Audio mock read;
extern "C" fn set_level: (writeback Device, i32) -> () with Audio mock write;
```

- `extern "C" fn` 显式声明符号、参数组和结果。`with Audio, IO` 列出需要的外部能力，`--allow` 可重复，放在运行模式之前。默认堆可用，外部声明显式要求的 `Alloc` 仍须授权。`--trust`、`--api` 和 `--layout` 可以在没有授权时查看。
- `extern "C" struct Device { release close_device; }` 声明不透明的唯一所有者。可加 `capability` 要求所有提及该句柄的外部签名显式列出能力。句柄不允许 Copy、clone 或直接访问载荷。退出作用域、替换旧值和丢弃结果时，解释器为实际拥有的句柄调用清理。清理符号不能在源码中直接调用。
- `shared` 只读，`writeback` 独占操作后归还，`move` 转出。后两种禁止与同一调用中其他实参共享该资源。传出所有权后，Accord 不再负责原绑定的清理。[注册示例](../../examples/ffi-register.ac)在成功时把缓冲区交给注册句柄，失败分支在移交前归还缓冲区。
- [布局示例](../../examples/ffi-layout.ac)用 `repr(C)` 或 `extern "C"` 声明按值结构，跨边界须实现 `Copy`。字段限整数和定长整数数组，按元素宽度自然对齐。`packed` 默认按 1 字节打包，`packed(n)` 限制字段对齐，`align(n)` 提升整体对齐。n 可取 1、2、4、8、16。`--layout` 给出模型的大小、对齐和偏移。原生布局仍须与目标 C 工具链核对。
- 包可以把 `repr(C) struct Packet` 和 `extern "C" fn` 留在模块内部，只公开调用它们的普通函数。适配器使用 `accord_record_Packet`。改动依赖别名不改变该类型的 C 名、`--layout` 输出或 `--api` 中的外部契约。调用方仍须显式授权所需能力。
- 同一份 C 输出可以多次使用同一声明。若两个不同的可达记录都生成 `accord_record_Packet`，即使字段相同，生成器也会报告两处声明位置。请修改其中一个结构的声明名。只导入而未用于该输出的记录不参与冲突检查。

`mock` 指定[外部调用的模拟行为](../../Accord/Frontend/Foreign.lean)。省略它时普通外部声明可检查，运行到未绑定符号时报 `UNBOUND_FFI`。解释器不装载外部库。支持的模拟行为如下。

| 写法 | 行为 |
| --- | --- |
| `const n`、`add`、`identity` | 返回 i32 常量、两数相加或原样返回。句柄原样返回需要 move |
| `open n`、`read`、`write`、`release` | 用一个模型槽模拟句柄及其整数状态。创建占用一份堆配额 |
| `consume` | 模拟外部接管并立即回收槽位，原所有者不再调用清理 |
| `register`、`unregister` | 复用移入的 `Owned(i32)` 槽位，模拟注销完成后回收 |
| `serial`、`concurrent` | [同步回调](../../examples/ffi-serial.ac)接收 `(i32 -> i32)` 和初值，连续调用两次。两种模式都禁止消费捕获环境，后者额外拒绝独占捕获 |

回调约定暂由模拟模式指定，执行器始终顺序运行。尚未模拟回调逃逸、真实线程或异步注销。授权和资源检查依赖作者提供的声明，无法验证外部代码是否保留地址或履行承诺。见[移交后重用堆对象](../../examples/invalid/ffi-moved.ac)和[并发回调独占捕获](../../examples/invalid/ffi-concurrent.ac)两个反例。

## 任务与等待

导入 `std.concurrency.task` 后，具名工作函数可按普通签名收取多项参数。用 `--allow Thread` 授权。

```accord
let a = task.spawn(weighted, left, right, first, mid);
let b = task.spawn(weighted, left, right, mid, stop);
let y = task.result(b);
let x = task.result(a);
```

[完整程序](../../Tests/fixtures/typed-task-shared.ac)中，两个任务都借读 `left` 和 `right`。必须等两个任务都结束，才能写入任一向量。区间由工作函数解释，检查器保护整个借读资源。若要把资源交给工作函数，用 `task.spawn_owned`，仍可混合传入 `ref` 参数。两种形式都拒绝 `mut` 工作参数。

`task.result` 消费任务并取回原类型的返回值，包括[携带向量的 Result](../../Tests/fixtures/typed-task-result.ac)。未领取的任务由作用域等待并清理。任务类型由局部绑定推导，工作入口须为具体静态函数。同时授权 `Thread` 与 `IO` 时，工作函数还可[独立打开、读取和关闭文件](../../Tests/fixtures/task-read.ac)，不可调用写入或追加操作。见[任务交接测试](../../Tests/Checks/CheckTypedTasks.lean)和[工作线程 I/O 测试](../../Tests/Checks/CheckTaskIO.lean)。

### 单整数回调接口

[双读示例](../../examples/tasks.ac)导入 `std.concurrency.task`。调用启动和等待函数需要 `--allow Thread`，单独导入不会获得或使用该授权。

```accord
import std.concurrency.task;

fn inspect = x: i32 -> i32 { add(x, 2) }

fn main = () -> i32 {
    let data = heap.new(40);
    let t = spawn(inspect, data);
    let n = result(t);
    data.write(n);
    data.read()
}
```

| 调用 | 交接与等待 |
|---|---|
| `spawn(inspect, data)` | 共享读取，所有相关任务都等待完毕后才能写入或移交 data。 |
| `spawn_owned(inspect, data)` | 输入随任务移走，原名失效。 |
| `result(t)` | 消费句柄，等待并取走结果。 |
| `join(t)` | 消费句柄，提前等待并丢弃结果。 |

作用域退出时，仍持有的任务会自动等待。把句柄移出作用域，等待义务也随之转移。[标准库源码](../../stdlib/concurrency/task.ac)里的 `join` 只把句柄移入自己的局部作用域。底层的 `wait_task` 只供清理调用。

平台契约沿用以下规则。

- `depends input` 表示返回句柄仍然借读 input。来源须为具名的 `shared Owned(i32)` 形参。移动、跨函数返回和封装到活动枚举载荷都保留这项依赖。等完一个任务只解除该任务的依赖。若借的是即将销毁的局部资源，拒绝返回。
- `sync` 表示平台承诺返回前完成同步，消费任务并结束外部访问。任务清理必须声明同步。`result(t)` 等待并取走 i32 结果，再次使用 t 会报 MOVED。未消费时，编译器沿正常和提前退出路径插入清理。任务形参若要换掉原任务，需要明确移交和返回。
- [移入输入](../../examples/task-owned.ac)的 `spawn_owned` 用 `move Owned(i32)`，不写 depends，原绑定随即失效。模拟器复用输入槽存放结果。共享版本新建独立的结果槽。
- `mock spawn` 先读取传入的整数，若提供工作函数则调用一次。工作函数限静态可知的普通 `i32 -> i32` 函数，不能继承启动方的外部授权。省略工作函数时直接以输入值为结果。`mock result` 和 `mock release` 分别模拟取结果和自动清理。`mock available` 用整数报告是否仍有模型配额，便于测试[启动失败](../../examples/task-failure.ac)。
- 任务按活跃的句柄槽登记和等待，同时记录可选的借读输入槽。`--trace` 中的 Start 和 Join 额外显示参考堆世代，方便辨认同槽复用。计算结果已经可用时，仍需等待才能解除借读。解释器为回放保留尚未汇合的实例，不启动系统线程。

```powershell
lake env lean --run Main.lean --allow Thread --trace examples/tasks.ac
lake env lean --run Main.lean --allow Thread --check examples/invalid/task-busy.ac
```

第一条返回 42。第二条在只等待了一个任务时写入同一缓冲区，报 `TASK_BUSY`。

原生执行会为每个成功启动的任务创建一个系统线程。内置的 `std.concurrency.task` 由平台提供，仍需显式授权 `Thread`。下面第二个例子还要为程序自己声明的 `can_start` 指定适配器。

```powershell
lake exe accord --allow Thread --native examples/tasks.ac
lake exe accord --allow Thread --host examples/hosts/admission.c --native examples/task-failure.ac
```

旧式 `spawn` 的工作函数只接收一个 `i32` 快照。原生后端拒绝工作函数直接或间接调用外部实现，包括没有声明额外能力的函数。系统启动失败报 `TASK_START` 并终止进程。[启动失败示例](../../examples/task-failure.ac)在创建线程前判断能否启动，拒绝时调用者仍可恢复。见[原生任务测试](../../Tests/Checks/CheckTasks.lean)。

## 逻辑契约

[std.lang.contract](../../stdlib/lang/contract.ac) 提供五个约束宏。使用它们的文件需要显式导入，其他模块内部的导入不会把宏带到当前作用域。函数返回类型后可以连续附加多条约束。实现头只接受类型限制。

[泛型示例](../../examples/contract.ac)先用 `restrict!(Copy, T)` 筛选类型，具体化后再检查 `requires!(x > 0)` 与 `ensures!(out == old(x))`。如果实参是布尔值，虽然满足 Copy，比较仍会在具体实例中报类型错误。值条件不参与选择 T。

旧源码迁移时，接口要求写成 `restrict!(Score, T)`，值条件写成 `requires!(positive(n))`。原先逗号分隔的接口和顶层 `&&` 分隔的条件分别写成多次宏调用，见 [Pair](../../examples/interfaces.ac) 和 [clamp](../../examples/clamp.ac)。四个旧逻辑关键字现在可以用作普通标识符。

```accord
import std.lang.contract;

total fn positive = n: i32 -> Bool { n > 0 }

fn use = n: i32 -> i32
    requires!(positive(n))
    ensures!(out == old(n))
{
    n
}

fn guarded = n: i32 -> i32 {
    if n <= 0 { return 0; }
    use(n)
}

fn main = () -> i32 { guarded(42) }
```

调用 use 前必须证明实参大于 0。这里提前返回排除了非正数。直接写 `use(0)` 会报「已证违反」，删掉 guarded 内的分支会报「无法证明」。两者都在执行前拒绝。诊断中的数字符号指当前检查路径上的值，不一定对应同名变量的最新值。

| 写法 | 检查位置 |
| --- | --- |
| `restrict!(I, T)` | 泛型特化时检查 T 是否实现 I |
| `requires!(P)` | 调用点证明，函数入口假设。main 的前提必须自行成立 |
| `ensures!(P)` | 每个正常返回出口，含早退与沿途清理。out 指结果，old(x) 指入口形参 |
| `maintains!(P)` | 同时要求入口和出口满足 P，允许中间短暂改变 |
| `preserves!(x)` | 出口证明 x 等于 old(x)，即使入口为 false 也须保持原值 |

- 契约接受整数或 Bool 的比较、布尔值及已验证的 total 谓词。需要同时满足多个条件时分别写多条 `requires!` 或 `ensures!`。当前值契约和 `total fn` 不支持 `and`、`or` 的短路分支。带逻辑契约的函数和 total 谓词采用直接调用，暂不作为函数值传递。普通类型模板可附加值契约，待使用的实例有具体类型后检查。类型函数、消去静态值参数的模板和泛型 total 谓词仍受限。
- `total fn` 暂限整数或 Bool 形参、单个 Bool 返回表达式且没有额外契约。按允许的操作检查函数体。拒绝递归、循环、可失败算术、堆操作和其他函数调用。执行预算不能证明终止。旧例的局部变量 `total` 仍合法。
- 普通函数可以使用堆。契约只观察标量，不能直接读取堆或引用复合资源端口。分开读取同一堆位置会得到独立的未知值。需要证明后再传入时，可先绑定要使用的值。
- 函数体中的受检加减可保留常量偏移。溢出检查、资源清理和业务判断仍由执行器完成。无法证明时不会自动插入运行时守卫。见[契约检查实现](../../Accord/IR/Logic.lean)和[前置条件反例](../../examples/invalid/contract.ac)。

### 自定义约束

```accord
import std.lang.contract;

fn positive_copy = A: Type -> n: Identifier -> Constraints {
    quote { restrict!(Copy, #A) requires!(#n > 0) ensures!(out == old(#n)) }
}

fn keep = x: T -> T positive_copy!(T, x) { x }
fn main = () -> i32 { keep(42) }
```

`Constraint` 生成一项，`Constraints` 生成至少一项。可以组合已有的宏，也可以在 `quote` 里直接写 `implements(T, I)`、`precondition(P)` 和 `postcondition(P)`，多条原始条件用分号分隔。宏只交付约束，不能插入声明或改写函数体。原始约束与类型函数中的布尔查询都先写类型，再写接口。标准库宏仍写 `restrict!(Copy, T)`，展开为 `implements(T, Copy)`。约束模板里的 `Interface`、`Type`、`Identifier` 各接收一个名字，`Expr` 接收表达式。语法展开和嵌套调用沿用模板预算。

类型选择仍有歧义时，作者可以在函数签名显式声明 `T: Type`，由调用者传入类型。对照[可推导的类型](../../examples/type-flow.ac)和[有歧义的调用](../../examples/invalid/ambiguous-type.ac)。公开摘要按实例记录接口、入口条件和出口保证。

## 公开契约

`pub fn` 的公开摘要可以独立导出，无需 main。在 PowerShell 7 中可以保存一份经过审阅的摘要，改动源码后检查兼容性。

```sh
lake env lean --run Main.lean --api examples/groups.ac > before.json
lake env lean --run Main.lean --check-api before.json examples/groups.ac
lake env lean --run Main.lean --api examples/groups.ac > after.json
lake env lean --run Main.lean --api-diff before.json after.json
```

[比较器](../../Accord/Api.lean)按函数名比较参数组、结果、可见结构和需求集合。删除函数、改变签名或结构、增加能力或泛型要求、扩大借用来源均报 `API_BREAK` 并退出 1。新增函数和缩小需求集合可以通过。私有函数不会单列，但其分配需求会沿函数引用传播，递归环只走一次。函数值引用和间接调用采用保守估计，接收未知回调按可能需要 Alloc 处理。这可能多报。外部声明的能力与隐式清理需求会沿调用关系传播。版本 2 新增 `trusted`（外部符号）和 `contracts`（外部交接、回调、能力与布局约定）。新增信任依赖或更改外部契约文本会触发差异，即使调用者自身签名未变。外部契约按完整条目保守比较，只缩小某个外部符号的能力要求也可能报告变化。版本 1 摘要按两项均为空读取。公开模板按已选中的具体实例导出，`requirements` 记录实例选用的接口和类型。没有实例的公开模板会报 API 错误。单源出口的 `result` 保留权限，`sources` 中的 `success borrows parameter #1` 指首个显式运行期形参。`sources` 还导出任务依赖。返回列从 0 编号，形参从 1 编号，均按展开后的布局计算。`depends` 指向借读的形参，`inherits` 表示从移入的任务继承依赖。这份摘要不检查 ABI、实现逻辑或任意谓词蕴含。

逻辑摘要也写入 `requirements`，先展开 total 谓词与契约简写。对 n 个形参，#1 到 #n 表示当前形参，下一位是结果，随后 n 位对应入口快照。新增 requires、删除 ensures 或撤销 total 都会报告差异。只添加保证或移除前提可以通过。比较按规范化后的条目进行，仍可能报告语义等价的改写。

## 检查和执行的边界

[词元和语法树](../../Accord/Frontend/Surface.lean)保留行列位置。[解析器](../../Accord/Frontend/Parser.lean)用括号和逗号确定实参边界。[降级](../../Accord/IR/Lower.lean)在同一棵控制流树上安排值计算和整槽操作。创建和移交经过 `Owner.Creation.step`，`L1.Unwind.unwind` 清理替换出的旧对象和沿途各层的局部对象。[`closeScopes`](../../Accord/IR/Lower/Cleanup.lean) 在归还和清理后记录新移交的外层绑定，[`joinBranches`](../../Accord/IR/Lower/Block.lean) 按绑定编号核对继续执行的路径。每个函数独立检查。跨帧传递堆资源时使用调用者的默认堆根，返回时保留该根。轨迹中的 `F heap` 结束建根帧的模型记录。解释器不会销毁系统分配器。

[降级器](../../Accord/IR/Lower.lean)用 [CheckedState](../../Accord/IR/CheckedState.lean) 记录创建、移交和作用域退出。执行检查时，选空槽和按槽查所有者使用已证明等价的实现。已验证且没有待交接字段的出口还可复用创建顺序，仍按原依赖检查清理后的父资源。通用出口保留完整检查。见[整槽清理证明](../../SHITalgebra/Derived/L1/L1Unwind.lean)。

[资源投影](../../Accord/IR/Flow.lean)保留块、顺序、分支、循环条件及出口。每个顺序块用 `E.build` 检查。默认堆上的独占整槽按活绑定对齐，严格槽号相同且控制流可直接表示的整棵树再交给 `E.check`。检查覆盖全部函数和分支。创建和写入的载荷用 0 占位。直接调用按 [`Op.effects`](../../Accord/IR/Instructions.lean) 一起投影共享读取、独占写回、移交和结果接收。装箱、拆箱及向量元素进出也在各自操作上投影。局部表用创建与移除表示责任变化，`port` 仍用于函数、外部调用及枚举匹配的边界。编译器还会[核对端口](../theory/reference/Interpreter.md#怎样核对端口前提)，保证在直接调用用到某个资源名时，入口已经交给本帧的责任与投影的登记一致。移交本身不触发物理分配或释放。[形参权限检查](../../Accord/IR/Access.lean)还会在最终过程上核对接收名、容器写入和所有权结果。共享参数按只读约束处理，未推广到持久别名或多分配器。

`fresh` 的槽号供当前静态表检查使用。执行时按实际路径选取空槽，随后按名字找到当前对象。整体替换先创建新对象，再交接和清理旧对象，因此即使下一步会释放旧对象，也需要足够的瞬时配额。可对照[循环替换示例](../../examples/control-flow.ac)的轨迹与堆配额测试。

[执行器](../../Accord/Interpreter/Runtime.lean)根据实际条件选择路径。每次调用有独立的值栈和名字表。传递堆资源的调用共用模型堆，按槽位和本次调用中腾空过的槽集合核对实际交接。执行时将计算出的 i32 按 32 位补码填入资源指令，通过 `Owner.evalWith Heap.step` 执行。函数正常返回时核对值栈已清空、返回位置齐全、没有多余的局部所有者或遗漏的活槽。运行时错误立即停止本次模拟，不模拟异常展开。默认预算为一百万个控制节点及操作，调用深度上限为 128 帧。预算耗尽只说明本次解释中止。

[提前返回证明](../../Accord/Proof/ReturnPath.lean)覆盖无循环且继续执行的分支槽位精确对齐的资源投影。返回边跳过后段，正常出口共用后段。检查器无需复制后段，Lean 证明每条完整返回路径都能在通过 E 检查的计划中观察到。[循环出口证明](../../Accord/Proof/LoopPath.lean)进一步处理精确对齐的循环。正常完成一轮和 `continue` 重测条件，`break` 跳到循环后段，`return` 退出函数。证明覆盖完整返回路径及其前缀。用 `lake env lean --run Tests/Checks/CheckProjection.lean` 可[按过程核对投影](../../Tests/Checks/CheckProjection.lean)。

[按名字衔接的证明](../../Accord/Proof/Replay.lean)覆盖通过 `Projection.check` 的无别名整槽投影。每条有限返回路径都能构造一个通过 E 检查的块。构造只允许在创建时重选被占用的槽，保留所有名字、投影值和操作顺序。前缀保持所有权一致，正常返回时清空参考堆。这个构造仅供证明使用。

[实际选槽证明](../../Accord/IR/Fresh.lean)使用相同的活名字集合，允许当前帧看不见调用者的部分对象。若执行帧和投影已对应，宽度覆盖所有绑定、数据与非零世代，且栈顶和配额满足要求，非根创建会选择实际堆中的第一个空槽并维持对应。证明包括定期快照，另验证本地根创建、固定槽冲突和零配额失败。

[整槽单步证明](../../Accord/Interpreter/Memory.lean)覆盖读取、写入、移交和释放。目标对象被任务借读时不能写、移交或释放。写入与释放还要求该对象本身没有未履行的等待义务。无关任务可以继续。未激活位置可以移交或清理，读写会被拒绝。活跃位置和未激活位置可能有相同的资源投影，证明可读还需核对变体标签。单帧对应关系要求不同绑定独占各自的槽。

[共享形参证明](../../Accord/IR/SharedCall.lean)单独记录从子帧形参到暂停帧实参的链接。两个活跃堆实参同槽时，仅两个共享参数可以同时进入。对 `sum(a, a)`，两次读取都能映回调用者的同一名字，堆数据和世代保持不变。`enter_shared_many` 覆盖任意个已绑定且活跃的纯共享堆实参，允许重复。`SharedInputs.compose` 把嵌套转借接回外层，`read_shared_at` 在调用者满足 `Matches` 时按位置核对单次读取。[混合入口](../../Accord/Proof/MixedEntry.lean)覆盖任意长度的实参列表。两个参数位置取得同一物理槽时，两者都必须是共享读。[调用前的证明](../theory/reference/Interpreter.md#直接调用能否进入)把别名、默认堆、普通写回变量和值栈所需的检查接到实际执行路径。深度允许时，直接调用一定能完成装入。子过程执行成功后，[返回布局和普通值](../theory/reference/Interpreter.md#子过程交回哪些值)都有保证。[归还资源时](../theory/reference/Interpreter.md#子过程归还哪些资源)，只读和独占写回形参、单个结果和复合资源列必须各自有唯一的交接位置。两个独占形参可以交换槽，移交出去的名字可以再次用作结果名。解释器仍执行物理槽核对与最终清理。

[跨层转借示例](../../Tests/fixtures/reborrow.ac)将同一个 `x` 借给两个 `ref` 形参，同时通过 `mut` 写入另一个对象。返回后可继续写入 `x`。[实际调用证明](../theory/reference/Interpreter.md#共享读怎样保持对象身份)覆盖这种重复转借和复合结果写回。对活跃的 `ref` 实参，成功返回时名字、槽号、世代、载荷和内部对象树保持不变。

[返回检查](../../Accord/Proof/ReturnSlots.lean)验证未移交的旧活槽数据相同且无腾空记录，新建或已移交且仍存活的槽在扫描范围内恰有一个接收名。共享堆的子调用归还时合并腾空记录。`Records.guard_eq` 给出与参考世代比较等价的条件，要求各槽世代单调，未腾空当且仅当世代不变。对于两帧有界且共享堆返回成功的调用，`leave_handoff` 覆盖任意数量的实参与结果列。未激活的枚举列可以在原帧扫描范围外。[从 None 写回 Some](../../Tests/fixtures/return-activation.ac) 时，该列首次收到活槽，执行器先扩大扫描范围，再核对每个活槽恰有一个接收名。`mut` 和按值 Move 对堆槽承担相同的接管义务。具体接收名仍取决于写回位置和结果布局。

[任务借读证明](../../Accord/Proof/TaskBridge.lean)将静态句柄名与执行器的活槽对应起来。等待之前两端都不能腾空。可用 `--trace` 里的 `Start` 和 `Join` 事件核对槽号与世代。给定局部输入的实际读者都有静态记录，启动、移动句柄和等待可保持这项覆盖。等待只撤销对应任务的借读。授权检查核对推导出的能力集合，外部声明的真实性仍由平台保证。

[源码解释定理](../../Accord/Proof/SourceSound.lean)从 `runSource` 追踪主帧和实际进入的子调用，区分直接调用、部分应用和闭包执行。主过程主体执行完就能清空名字和堆槽并通过 `finish`，此后单独检查入口结果的类型和配额恢复。每个已完成过程的整槽回放闭合，已完成指令的任何前缀都有安全回放。见[证明与边界](../theory/reference/Interpreter.md)。[复制证明](../../Accord/IR/Duplicate.lean)另核对普通复制的活跃源、未激活位置和配额失败。运行 `lake env lean --run Tests/Checks/CheckHandoff.lean` 可[核对原生程序实际交接的对象](../../Tests/Checks/CheckHandoff.lean)。

[中断前缀定理](../../Accord/Proof/PrefixSafety.lean)区分静态拒绝、过程执行中断和过程完成后的入口检查失败。对于已进入驱动且中断的受检过程（调用深度不超过 128 帧），固定初始帧、控制树、预算和错误后，本帧已完成的指令序列唯一，其整槽投影的每个前缀都安全。失败指令内部的部分工作不计入该序列。中断时可能仍有活资源，不保证清理或回滚。

解释器按确定性顺序模拟外部调用与任务。C11 后端对顺序程序、显式绑定的 C 适配器和标准库任务做了可执行验证。源码解析的语义保真、所有物理操作的对应及所有调度下的生成代码安全仍未证明。

**C11 代码生成与优化**

[C11 浮点运算](../../Accord/Backend/C11/Float.h)保留非 NaN 结果的原位串，算术产生的 NaN 统一为 `0x7ff8000000000000`。Clang 优先走直接返回路径。位串转换本身不规范化 NaN。

[向量循环的布局复用](../../Accord/Optimization/C11LoopView.lean)只用于能从实际操作确认同一密集缓冲区及布局保持不变的访问。Clang 路径下，首次循环条件成立后准备一次视图，读写仍检查动态下标。扩容、未知调用和 `continue` 等情况沿用普通路径。用 `lake env lean --run Tests/Checks/CheckLoopView.lean` 检查选择和错误顺序。

[循环边界检查](../../Accord/Optimization/C11LoopBound.lean)利用 `i < limit` 和循环尾的无符号受检加一。在实际逻辑长度与已初始化长度都覆盖上界时，快版省去逐次下标检查。入口条件不满足时仍执行带检查的原循环。运行 `lake env lean --run Tests/Checks/CheckLoopBound.lean` 可验证两条路径。

[向量返回槽](../../Accord/Optimization/C11ResultSlot.lean)在范围已知的快版中检查每条正常路径。若各路径都恰好写出一次布局一致的复合结果，且仅含 1 至 4 个非资源字段，调用与解包在局部数组中完成。其他调用继续复用原暂存区。守卫回退时，读取访问器只对普通数值下标重建参数，保留其他表示和原有检查。

[重复扫描的加法检查](../../Accord/Optimization/C11LoopGrowth.lean)只处理一轮最多给每格加一次固定正整数的无符号更新。编译期用外层轮数上界算出每格允许的最大初值。运行时在外层循环前只检查实际要扫描的前缀。预检与原范围判定都通过时，快版去掉载荷加法的逐次检查。预检失败走带检查的视图版本，识别失败保留原代码生成策略。运行 `lake env lean --run Tests/Checks/CheckLoopGrowth.lean` 可核对部分写入与报错顺序。

[整数值域传播](../../Accord/Optimization/C11ValueRange.lean)分析纯计算块。[记录循环不变量](../../Accord/Optimization/C11RecordRange.lean)用于扁平记录的有界增量，只有同下标读写、初态与回边都能保证安全时才去掉相应检查。运行 `lake env lean --run Tests/Checks/CheckInterval.lean` 和 `lake env lean --run Tests/Checks/CheckRecordRange.lean` 可核对区间和失败前的写入。

[浮点值域与转换](../../Accord/Optimization/C11FloatRange.lean)按位恢复有限值上界，记录更新须在写回后重建入口界。无法排除 NaN 或转换溢出时保留原检查。运行 `lake env lean --run Tests/Checks/CheckFloatRange.lean` 和 `lake env lean --run Tests/Checks/CheckFloatLoop.lean` 可核对两类路径。

[计数循环分析](../../Accord/Optimization/C11Counter.lean)从严格小于条件推导计数值上界，检查唯一写回和嵌套改写。运行 `lake env lean --run Tests/Checks/CheckCounter.lean` 验证边界。SQL、音频和光追的复测脚本为 [`bench/G4Replay.ps1`](../../bench/G4Replay.ps1)，使用方法见 [基准复现](../../bench/README.md)。

C11 后端可将一至四个整数、布尔或浮点字段放入已有的普通值槽。嵌套记录或更大的记录仍可能涉及堆存储。这个选择不改变源码的 Copy 和 Move 规则。见[小记录分配测试](../../Tests/Checks/CheckSmallRecords.lean)和[四字段测试](../../Tests/Checks/CheckSpecialize.lean)。

[局部值移交](../../Accord/Optimization/C11Transfer.lean)在 C11 分配物理槽后进行。相邻的同槽自赋可以消去。复合结果若只隔投影端口就返回，最后一次读取的受管局部值可以直接交给结果槽。写回参数保持原路径，有实际清理操作时保留结果快照。

[向量数值快照](../../Accord/Optimization/C11Snapshot.lean)只在生成的托管 C11 代码同时用到任务与普通向量写入时启用。追加或覆盖时，5 到 7 个纯数值字段若至多有一个字段需要单独的高 32 位，就把它们装入现有值槽。读取仍返回独立值，后续覆盖、弹出或释放容器不影响旧快照。资源槽、闭包和不能完整表示的记录沿用原路径。这里省去的是后端内部记录的引用计数，用户定义的计数逻辑和 `Release` 规则保持原样。

[缓冲区访问](../../Accord/Optimization/C11BufferAccess.lean)与[整数运算](../../Accord/Backend/C11/Integer.h)在 C11 发射时处理。同块内读取缓冲区头部、访问同一缓冲区的元素、丢弃或写回原头部这三步满足匹配条件时，省去头部副本。元素保持独立快照，资源投影保留原读写。生成的 `ac_fnN` 使用内部链接，跨文件调用通过导出包装。Clang 可用带溢出判断的加法执行普通 `i64` 加法。`i64` 除法和取余在运算前都拒绝零除数和最小值与 −1 的组合。

## 复现验证

`lake build` 包含 [Tests/Interpreter.lean](../../Tests/Interpreter.lean) 中的 `#guard` 断言，涵盖复合数据、函数、控制流、绑定与替换、整数计算及资源计划与执行的对照。可用 `lake env lean Tests/Interpreter.lean` 单独复跑。要用 Clang 对照解释结果、原生输出和资源清理次数，先运行 `lake build accord`，再运行 [`lake env lean --run Tests/Checks/CheckC11.lean`](../../Tests/Checks/CheckC11.lean)。下表给出在仓库根目录执行各条命令的预期结果。

| `lake env lean --run Main.lean` 后的参数 | 观测结果 | 退出码 |
| --- | --- | --- |
| `--trace examples/control-flow.ac` | 两次换槽，跳转前清理本轮局部对象，最后清理 answer、heap，返回 42 | 0 |
| `--heap-limit 3 examples/control-flow.ac` | 返回 42 | 0 |
| `--heap-limit 2 examples/control-flow.ac` | 报 OOM，#new 分配失败 | 1 |
| `--check examples/invalid/jump-owner.ac` | 第 5 行第 9 列报 SCOPE，外层 a 已移交 | 1 |
| `--trace examples/bindings.ac` | 先清理 #old，退出时依次清理 a@4:9、old、b、heap，返回 42 | 0 |
| `--heap-limit 3 examples/bindings.ac` | 返回 42 | 0 |
| `--heap-limit 2 examples/bindings.ac` | 创建 #new 时报告 OOM | 1 |
| `--check examples/invalid/shadow-moved.ac` | 第 6 行第 9 列报 MOVED，指向声明 4:13、移交 5:17 | 1 |
| `--check examples/self-move.ac` | 两条警告并输出 OK | 0 |
| `--trace examples/self-move.ac` | 同样两条警告，对象仅释放一次，返回 42 | 0 |
| `--trace examples/clone.ac` | 修改 b 后 a 仍为 7，b 为 35，依次清理 b、a 和默认堆根，返回 42 | 0 |
| `--heap-limit 1 examples/clone.ac` | 克隆时报告 b 分配失败，报 OOM | 1 |
| `--check examples/invalid/copy-owner.ac` | 第 3 行第 13 列报 UNBOUND，提示直接绑定 Copy 值或使用 `clone(a)` | 1 |
| `--trace examples/scope.ac` | 三轮各清理一次 step。最后一轮清理顺序为 saved、step、total、heap，返回 6 | 0 |
| `--check examples/invalid/moved.ac` | 即使分支条件恒假，仍在第 5 行第 16 列拒绝读取已移交的 a，报 MOVED | 1 |
| `--check examples/invalid/div-zero.ac` | OK | 0 |
| `examples/invalid/div-zero.ac` | 第 2 行第 7 列报 DIV_ZERO | 1 |
