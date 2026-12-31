# Accord 2.0 简明语言手册

这份手册面向第一次写 v2 程序的人。更多用法见[解释器手册](language/README.md)和[示例目录](../examples/README.md)。

## 跑通第一个文件

把这段保存为 `hello.ac`。它把两个十进制数字组合成 42。

```accord
fn combine = (high: i32, low: i32) -> i32 {
    high * 10 + low
}

fn main = () -> i32 {
    combine(4, 2)
}
```

按[项目说明](../README.md)准备 Lean 和 Clang。在仓库根目录执行，把 `$src` 换成文件的实际路径。Windows 上用 x64 Developer PowerShell。

```powershell
lake build accord
$ac = '.\.lake\build\bin\accord.exe'
$src = '.\hello.ac'
& $ac --check $src
& $ac --trace $src
& $ac --native $src
```

检查成功打印 `OK`。后两条分别解释执行和用 Clang 编译运行，都打印 `42`，进程退出码为 0。`--trace` 将解释器的资源事件写入标准错误。检查通过后，某项操作仍可能收到 `C11` 后端诊断。

要反复检查一个入口，运行 `& $ac --incremental --check $src`，每次保存后输入一行 `build`。遇到错误可以修改文件再试。每行 JSON 的 `ok` 表示本次是否通过。输入 `reset` 清空缓存，`quit` 退出。[常驻检查测试](../Tests/Checks/CheckIncremental.lean)演示了如何从脚本发送这些命令。

### 查看入口需要的能力

运行 `& $ac --inspect examples/release.ac` 可以在授权前查看程序。该示例的清理方法会调用 `handoff`，所以 `inspection.capabilities` 包含 `Audio`。换用 `--check` 会报告缺少授权，加上 `--allow Audio --check` 才能通过。

`--inspect` 执行宏展开、类型、资源和逻辑检查，不接受 `--allow`、不授予能力、不生成或运行目标程序。单次命令向标准输出写一行 JSON。成功时退出码为 0，源码检查失败时为 1，返回 `ok: false`、`error` 和 `warnings`。编辑器可以用 `--incremental --inspect` 复用同一协议和缓存。

| 成功结果中的字段 | 含义 |
| --- | --- |
| `inspection.capabilities` | 从 main 可达的外部契约要求显式授权的能力，包含函数值、工作函数和自动清理引入的依赖 |
| `inspection.alloc` | 普通分配需求。外部契约显式要求的 `Alloc` 仍会单独列入能力清单 |
| `inspection.trusted` | 从入口可达的外部符号 |
| `inspection.functions` | 检查后的过程及直接依赖。`name` 为过程名，有声明时附文件和从 1 开始的行、列。`calls` 包含直接依赖的过程名，`directCapabilities` 和 `directAlloc` 记录当前过程的直接需求。`sources` 为每项直接能力提供一个宿主符号示例 |

静态依赖可能包含运行时没有走到的分支。不要把所有过程的能力取并集当作入口需求，未调用的函数也可能出现在表里。

## 在多个文件里复用函数

把上例的 `combine` 移到 [src/math/digits.ac](../examples/imports/src/math/digits.ac)，在声明前加 `pub`。同文件内的辅助函数 `tens` 可以保持私有。[src/main.ac](../examples/imports/src/main.ac) 只需写

```accord
import math.digits;

fn main = () -> i32 {
    combine(4, 2)
}
```

在仓库根目录运行 `& $ac --native examples/imports/src/main.ac`，仍然得到 `42`。导入写在声明之前，路径从源码根开始。哪个文件用到名字，就在哪个文件直接导入定义它的模块。

如果两个模块都提供 `add`，用 `import!` 给它们各取一个名字。还可以把模块传给一个在编译期选择实现的函数。

```accord
let full = import!(math.full);

fn calculate = m: Module -> x: i32 -> y: i32 -> i32 {
    m.add(x, y)
}

fn main = () -> i32 {
    let ones = import!(math.ones);
    let total = calculate(full, 18, 18);
    let digit = calculate(ones, 21, 5);
    total + digit
}
```

[完整例子](../examples/module-values/src/main.ac)里 `full.add` 返回 36，`ones.add` 只取 26 的个位。运行 `& $ac --native examples/module-values/src/main.ac` 得到 `42`。只使用一次时直接写 `ones.add(21, 5)` 即可。

共享函数和类型放进 `.ac`，用 `import` 让多个入口复用。需要给整个目录自动加上相同的导入或宏时，用最近的 [`default.ach`](language/README.md#目录源码前缀)。同一个普通函数随前缀进入多个模块会重名。

需要让调用方持有句柄，又不允许它随意造一份时，在定义模块写

```accord
pub opaque struct Block { offset: usize }
```

其他模块能按函数签名接收、移交和借用 `Block`。只有定义模块可以构造、解构、操作字段和显式克隆。默认按 Move 传递。若所有字段都可复制且没有清理义务，定义模块还可以写 `impl Copy for Block {}`，允许调用方复制整个值，同时保持字段私有。需要维护额外状态的复制操作由定义模块提供显式函数。[不透明记录测试](../Tests/Checks/CheckOpaque.lean)列出了模块边界两侧允许和拒绝的操作。

## 读写代码

- **调用**用括号包住实参，多个实参用逗号分隔。`f` 取函数值，`f()` 调用零参函数，`f(g(x), y)` 先算 `g(x)` 再求 `y`。传负数写 `f(-1)`，`f - 1` 表示减法。`(x: i32, y: i32)` 是一组参数，必须一次给齐。`x: i32 -> y: i32` 分成两组，允许先传 `x`。见[参数组与调用](language/README.md#参数组与调用)。
- **绑定**用 `let n: i32 = 0;`，已有绑定用 `n = n + 1;`。语句以分号结束。块尾表达式省略分号，提前返回写 `return n;`。无数据时返回 `()`。
- **控制流**用 `if`、`while`、`break;`、`continue;` 和 `match`。正常返回的路径都要给出对应类型的值。见[循环与提前退出](../examples/control-flow.ac)。
- **整数**常用 `i32`、`u8` 和下标类型 `usize`。普通算术检查溢出。转换要显式写出，例如 `let b = as_overflow(u8, n);`，再读 `b.overflow` 和 `b.value`。有意保留低八位时才忽略溢出。见[整数示例](../examples/integers.ac)。
- **浮点数**用 `f64`，例如 `let x = 1.25 * 1e2;`。整数不会自动转换。`import std.numeric.float;` 提供从字节区间解析的 `float.parse` 和向字节向量追加文本的 [`float.append_decimal6`](language/math89.md#浮点数的十进制输出)。见[浮点示例](../Tests/fixtures/f64.ac)和[解析与格式化实现](../stdlib/numeric/float.ac)。
- **标量数学**可在工作线程中使用。`import std.numeric.math;` 后写 `let radius = math.sqrt(x * x + y * y);`。`math.tan_reduced` 的输入用弧度表示，绝对值超过 `1.0471975511965979` 时返回 NaN。其他函数的输入范围见[数学库源码](../stdlib/numeric/math.ac)。

## 谁在调用后还能用这个值

```accord
fn bump = x: mut Owned(i32) -> () {
    let old = x.read();
    x.write(old + 1);
    return ();
}

fn main = () -> i32 {
    let a = heap.new(41);
    let b = a;
    bump(b);
    b.read()
}
```

| 形参 | 调用后 |
| --- | --- |
| `x: T` | 整数、`Bool`、`()` 等 `Copy` 值仍可用。其余按值移交，原绑定失效。 |
| `x: ref T` | 只读，允许对同一对象传入多个只读实参。 |
| `x: mut T` | 独占使用，返回时写回调用者。返回 `Err` 也会写回，之前的修改仍在。 |

调用处都直接写名字。`ref` 和 `mut` 用在形参上。上例把所有权交给 `b`，打印 `42`，离开作用域时自动清理。将末行的 `b.read()` 替换为 `a.read()`，`--check` 应拒绝。看[只读与独占调用](../examples/resource-calls.ac)和[错误返回时的写回](../examples/mut-result.ac)。

`struct Span { start: usize, stop: usize }` 用 `Span(0, 2)` 构造，按 `s.start` 访问。可复制的记录显式加 `impl Copy for Span {}`，编译器检查字段。持有 `Owned` 或 `Vec` 的对象按所有权移交。需要独立副本时先确认类型支持 [`clone`](../examples/clone.ac)。

## 处理字节和失败

```accord
import std.collections.vec;

fn main = () -> i32 {
    let made = Vec.try_new(u8, 1);
    match made {
        Err(_) => { return -1; }
        Ok(v) => {
            let pushed = vec.try_push(v, 42);
            match pushed { Ok(_) => {} Err(_) => { return -2; } }
            let found = vec.get(v, 0);
            match found {
                None => { return -3; }
                Some(byte) => {
                    let n = as_overflow(i32, byte);
                    return n.value;
                }
            }
        }
    }
}
```

这个程序打印 `42`。`Result(T, E)` 用 `Ok` 和 `Err` 表示成功与失败，`Option(T)` 用 `Some` 和 `None` 表示有值与缺失。构造类型不明确时写注解，例如 `let x: Option(i32) = Some(42);`。

如果函数也返回 `Result` 且错误类型相同，可以写 `let ram = Vec.try_new(i32, 4096).try!();`。成功后直接使用 `ram`，失败时返回原错误并清理已取得的局部资源。如果成功值是 `()`，可以像[写入文本](language/string.md)那样直接写 `string.try_append(name, "猫").try!();`。需要区分失败原因或在当前函数恢复时用 `match`。见[连续申请四个缓冲区](../examples/try-bind.ac)。

- `Vec.try_new(u8, 4096)` 只预留容量，长度为零。先 `vec.try_push` 初始化，`vec.set(v, i, x)` 只覆盖已有元素并返回 `Bool`。`get` 和 `set` 需要 `Copy`。移动元素用 [`vec.pop`](../examples/vec-owned.ac)。
- 处理文本时可用 `Vec(u8)` 加左闭右开字节区间 `[start, stop)`。跨结构保存位置用下标或 ID，访问时检查范围。当前支持的元素类型见[动态向量](language/README.md#动态向量)。
- 让 `$src` 指向上面的字节向量示例文件，运行 `& $ac --heap-limit 0 $src`，应打印 `-1`。该参数限制解释器的模型堆。原生分配与释放需要另行测量。

## 接真实输入

- 在具名任务里借读路径、独立打开并读取文件需要同时授权 `Thread` 和 `IO`。工作线程不能写入、追加或传递文件句柄。见[只读任务示例](../Tests/fixtures/task-read.ac)和[权限测试](../Tests/Checks/CheckTaskIO.lean)。
- 用 `io.open_append(path, 0, vec.len(path))` 保留已有内容，重要日志需要分别处理写入、同步和关闭的错误。见[追加与重开示例](../Tests/fixtures/file-append.ac)。
- Windows x64 的 [TCP 和 UDP 示例](../Tests/fixtures/platform-net.ac)使用 `std.platform.net`，[目录示例](../Tests/fixtures/platform-dir.ac)使用 `std.platform.dir`。通过 `--host stdlib/hosts/windows.c` 选择平台实现，并按需授权 `IO` 和 `Net`。[平台测试脚本](../Tests/Checks/CheckPlatform.ps1)负责准备目录和网络对端。

写命令行工具时显式导入 `std.platform.process` 或 `std.platform.io`，原生程序会把 `main` 的返回值作为退出码。需要读写时，构建或运行命令加 `--allow IO`。例如保存为 `show.ac`，在仓库根目录执行 `& $ac --allow IO --native show.ac -- "中文 路径.txt"`。独立构建用 `& $ac --allow IO --build show.exe show.ac`。

```accord
import std.platform.io;

fn show = () -> Result((), IoError) {
    let path = io.arg(0).try!();
    let file = io.open(path, 0, vec.len(path)).try!();
    let bytes = io.read_all(file).try!();
    io.write_bytes(1, bytes, 0, vec.len(bytes))
}

fn main = () -> i32 {
    if process_argc() != 1 { return 64; }
    let result = show();
    match result {
        Ok(_) => { return 0; }
        Err(_) => { return 2; }
    }
}
```

这个例子读完整个文件才输出。大文件可以[逐字节处理](../Tests/fixtures/process-copy.ac)。文件随作用域关闭，范围采用左闭右开区间。详见[进程参数](../stdlib/platform/process.ac)和[字节 I/O](../stdlib/platform/io.ac)。

保存数据时，可以用 `io.create_new` 独占创建同目录临时文件，依次检查 `io.write_file`、`io.sync`、`io.close` 的结果，再调用 `io.replace`。显式关闭会消耗句柄，能报告延迟写入错误。参见[发布示例](../Tests/fixtures/file-commit.ac)和[文件操作测试](../Tests/Checks/CheckFileIO.lean)。

### 绑定自己的 C 适配器

[输入示例](../examples/ffi-generated.ac)在解释器中使用 `mock`，原生模式可以绑定[输入适配器](../examples/hosts/input.c)。在仓库根目录沿用上面的 `$ac`，选一个尚不存在的输出文件。

```powershell
& $ac --allow IO examples/ffi-generated.ac
& $ac --allow IO --host examples/hosts/input.c --build read.exe examples/ffi-generated.ac
'A' | .\read.exe
'B' | .\read.exe
```

第一条打印固定值 `42`。同一个原生程序随后分别打印 `65` 和 `66`。适配器读一个字节，文件结束返回 `-1`。二进制样本应按原始字节传入。只加载读过且信任的 C 代码，`--allow IO` 授权调用，无法限制 C 进程的其他行为。详见[原生外部调用](language/README.md#原生外部调用)。
