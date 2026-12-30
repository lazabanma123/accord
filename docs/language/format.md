# 在字节向量里读写十进制整数

[std.text.fmt](../../stdlib/text/fmt.ac) 直接使用 `Vec(u8)`。下面的程序把 `-42` 追加为三个 ASCII 字节，再从同一段字节读回原数，成功时输出 `42`。

```accord
import std.text.fmt;

fn run = () -> Result(i32, AllocError) {
    let bytes = Vec.try_new(u8, 20).try!();
    let n: i64 = -42;
    display(n, bytes).try!();
    let parsed = fmt.parse_i64(bytes, 0, vec.len(bytes));
    match parsed {
        Some(value) => { if value == n { return Ok(42); } return Ok(1); }
        None => { return Ok(2); }
    }
}

fn main = () -> i32 {
    let result = run();
    match result { Ok(code) => { return code; } Err(_) => { return -1; } }
}
```

## 写入

`display(value, out)` 借读值，向 `mut Vec(u8)` 追加十进制文本，返回 `Result((), AllocError)`。`i8` 到 `i64`、`u8` 到 `u64` 和 `usize` 都实现了 `Display`。自定义类型可参考[票号示例](../../Tests/fixtures/format84.ac)中的 `impl Display for Ticket`。已知类型时也可直接写 `fmt.append_i64(out, value)` 或 `fmt.append_u64(out, value)`。

只有负数带前导 `-`，零写成 `0`。输出不含分隔符或结束字节。单个整数最多占 20 字节。扩容失败时，原有内容和已写入的前缀都会保留。若调用者需要完整结果，先检查返回值再使用新增的字节。

## 读取

`fmt.parse_i64(bytes, start, stop)` 和 `fmt.parse_u64(bytes, start, stop)` 借读 `[start, stop)`，分别返回 `Option(i64)` 和 `Option(u64)`。两者都要求至少一个 ASCII 数字，允许前导零。有符号版本允许一个前导 `+` 或 `-`，`-0` 返回零。无符号版本只接受数字。

空串、逆向区间、越界、空白、额外字节和数值溢出均返回 `None`。从一行记录中读取数字时，先选定数字所在的区间。浮点文本另见 [std.numeric.float](../../stdlib/numeric/float.ac)。

在仓库根目录运行 `lake exe accord Tests/fixtures/format84.ac` 或 `lake exe accord --native Tests/fixtures/format84.ac`，预期输出 `42`。
