# UTF-8 字面量与动态字符串

固定文本写成双引号字面量。下面的程序把“猫”追加到已有的一个字节之后，再按字节读取长度。成功返回 42。

```accord
import std.text.string;

fn check = () -> Result(i32, AllocError) {
    let name = String.try_from("a").try!();
    string.try_append(name, "猫").try!();
    if string.len(name) == 4 { return Ok(42); }
    Ok(0)
}

fn main = () -> i32 {
    let result = check();
    match result { Ok(n) => { return n; } Err(_) => { return -1; } }
}
```

## 字节字面量

`b'A'` 是值为 65 的 `u8`，`"A"` 是长度为 1 的 `Str`。单引号内可以写一个可打印的 ASCII 字符，或一次转义。可用 `\n`、`\r`、`\t`、`\0`、`\\`、`\'`、`\"` 和恰好两位十六进制的 `\xHH`。例如 `b'\xFF'` 表示 255。空内容、多个字符、非 ASCII 字符和不完整的转义均报 `BYTE`。要表示“猫”请写 `"猫"`，解码方法见下文。

## 固定文本

字面量的类型是 `Str`，可复制、传参、返回。源码保留 UTF-8 原字节，不做 Unicode 归一化。可写 `\n`、`\r`、`\t`、`\0`、`\"` 和 `\\`。引号内的 `//` 是文本。未知转义或缺少结尾引号会在编译期报错。单个字面量必须写在一行内，解码后的字节数须能放进目标平台的 `usize`。

导入 [std.text.str](../../stdlib/text/str.ac) 后，`str.len("猫")` 得到 3，`str.get("猫", 0)` 得到 `Some(231)`，下标 3 得到 `None`。这些下标以字节计，不能用来计算用户看到的字符数。C11 产物把字面量存成静态只读字节，长度单独传递，内嵌 NUL 不会截断。它不需要堆配额。`str.len` 目前按原语直接调用。若要传给高阶函数，可先定义 `fn size = s: Str -> usize { str.len(s) }`。当前未定义 `Str` 的外部 ABI 或元素布局，因此不能直接写 `Vec(Str)`。

## 动态文本与外部字节

[std.text.string](../../stdlib/text/string.ac) 引入上述只读接口和 [std.text.utf8](../../stdlib/text/utf8.ac)。`String` 独占一个私有的 `Vec(u8)`，按普通 Move 规则移交和清理。区间均为左闭右开的字节区间。边界内的空区间有效，倒序或越界区间无效。

| 调用 | 行为 |
| --- | --- |
| `utf8.valid(data, start, stop)` | 只校验所选区间，接受 NUL，拒绝截断、多余续字节、过长编码、代理项和超出 U+10FFFF 的值 |
| `utf8.next(data, start)` | 从字节位置 `start` 读取一个标量，返回 `Option(Utf8Scalar)` |
| `utf8.prev(data, stop)` | 读取紧挨右边界 `stop` 之前的一个标量，返回 `Option(Utf8Scalar)` |
| `string.eq_range(data, start, stop, text)` | 将缓冲区片段与 `Str` 逐字节比较，无须复制或验证区间外的内容 |
| `string.eq_ascii_ignore_case(data, start, stop, text)` | 只折叠 ASCII 大写字母，其他字节逐个比较 |
| `String.try_new(capacity)`、`String.try_from(text)` | 建空串或复制静态文本，最小容量为 1，返回 `Result(String, AllocError)` |
| `String.from_bytes(data)` | 消费向量，校验通过时直接接管并返回 `Some(s)`，其中 `s` 是新字符串，否则清理输入并返回 `None`。需要保留无效输入时请先用 `utf8.valid` |
| `string.len(s)`、`string.get(s, i)` | 借读动态串，分别返回 `usize` 和 `Option(u8)` |
| `string.try_append(s, text)`、`string.try_append_bytes(out, text)` | 将 `Str` 追加到动态串或字节向量，返回 `Result((), AllocError)`。向量原有内容可以是任意字节 |

### 按标量移动

`Utf8Scalar` 可复制。`value: i32` 是 Unicode 标量值，`start: usize` 和 `stop: usize` 指明半开字节区间。若 `data` 中是 `"A猫🙂"`，则 `utf8.next(data, 1)` 与 `utf8.prev(data, 4)` 都得到值为 `0x732B`、区间为 `[1, 4)` 的“猫”。继续向前传入 `stop`，向后传入 `start`。

两个操作只检查当前位置相邻的至多四个字节，不分配新缓冲区。越界、已经到达该方向的尽头、位置落在编码内部或相邻标量无效都会返回 `None`。它们不会跳过坏字节。完整区间仍用 `utf8.valid` 校验。标量边界、字素簇和显示列宽是不同概念。见[双向解码测试](../../Tests/fixtures/utf8-scalar.ac)。

### 追加失败

两种追加遇到扩容失败都会撤销本次已追加的字节，长度和原文保持不变，已经扩大的容量可能保留。对网络或文件缓冲区，可以直接比较 `string.eq_range(data, 0, 4, "GET ")`，无需先申请一个动态串。

[字面量回归](../../Tests/fixtures/literals83.ac)和[动态串回归](../../Tests/fixtures/string83.ac)均应输出 42。运行 `lake exe accord --heap-limit 1 Tests/fixtures/string83.ac`，程序在写入“猫”的首字节后遇到扩容失败，复查原串仍是“a”后返回 43。
