# 文件、回环发送与单调时钟

从仓库根目录运行。以下示例使用 Windows x64 Developer PowerShell 7.4 或更新版本、C++ 工具及 Windows SDK。先运行 `lake build accord`。授权控制静态准入，显式绑定的 [Windows C 适配器](../../stdlib/hosts/windows.c) 属于可信代码。解释器没有这些平台调用的模拟实现。

## 读取、保存和列出文件

导入 [`std.platform.fs`](../../stdlib/platform/fs.ac) 后，路径和文件内容都使用 `Vec(u8)`。路径按 [`std.platform.io`](../../stdlib/platform/io.ac) 的约定提供完整字节序列，不包含结尾 NUL。原生文件操作需要 `--allow IO`。程序调用目录枚举时还需指定适配器。

| 调用 | 成功结果 | 失败和资源边界 |
| --- | --- | --- |
| `fs.read_file(path)` | `Ok(bytes)`，包含完整文件，空文件也可读取 | 读取、分配或关闭失败时返回 `Err`，不交付部分结果 |
| `fs.write_file(path, bytes)` | `Ok(())`，已检查写入、同步和关闭 | 打开成功即截断旧文件，失败可能留下部分数据。需要替换旧文件时见[临时文件发布示例](../../Tests/fixtures/file-commit.ac) |
| `fs.list(path)` | `Ok(entries)`，持有一层目录的 `Vec(DirEntry)` | 游标在返回前关闭，名称归各条目所有。出错时丢弃本次结果 |

三者都返回 `Result`，错误类型为 `IoError`。读取和枚举将全部结果放入内存。分块读文件可用 `io.read_some`，逐项列目录可用 [`dir.next`](../../stdlib/platform/dir.ac)。枚举顺序由系统决定，目录和路径需稳定可信。适配器拒绝根目录本身及枚举条目中的重解析点，不隔离父路径，也不防止并发替换。

[示例程序](../../Tests/fixtures/platform87-fs.ac)收到一个路径时列出目录，收到两个路径时将第一个文件完整复制到第二个路径。以下命令只枚举目录。

```powershell
lake exe accord --allow IO --host stdlib/hosts/windows.c --native Tests/fixtures/platform87-fs.ac -- stdlib
```

## 分块读取文件

导入 `std.platform.io` 后，`io.read_some(file, bytes)` 将从当前位置读到的至多 1024 字节追加到 `Vec(u8)`。返回的 `Result(usize, IoError)` 报告本次追加量。正数即使不足一块也要继续读，只有 `Ok(0)` 表示文件结束。若需复用同一块空间，处理完本块后调用 `bytes.clear()`。

- 发生读取错误时返回 `Err(ReadFailed)`，本块内已读到的前缀也不会追加。
- 追加时内存不足返回 `Err(NoBuffer)`。失败时原有字节和长度不变，容量可能已增长，文件位置也可能已前进。重试同一次调用不能保证读到丢弃的字节。
- `io.read_all(file)` 循环读取到文件末尾。它和 `io.read_some` 都借用句柄，由调用者决定何时关闭。`fs.read_file` 在成功返回前还会检查关闭结果。

原生入口 [`process_file_read`](../../stdlib/platform/process.ac) 通过 [`fread`](../../Accord/Backend/C11/Process.h) 读取文件，返回 `ProcessReadChunk`。只有前 `count` 个字节有效，负数表示错误。逐字节的 `process_read` 仍然可用。两种入口都要求 `IO`。见[分块读取与重复 EOF](../../Tests/fixtures/process-read-some.ac)和[故障测试](../../Tests/Checks/CheckProcess.lean)。

## 发送一块 TCP 数据

[`std.platform.net`](../../stdlib/platform/net.ac) 的 `net_send_all(stream, block, count)` 独占借用 `TcpStream`，只读借用 `Array(u8, 4096)`，按 `usize` 长度发送前 `count` 个字节。发送前如果仍有暂存数据，先交付这些字节。长度为零时仍冲刷已有数据。写端保持打开，结束发送时另调 `net_finish`。

- 返回 `0` 表示本机套接字已接受这些数据。对端应用是否收到仍需协议确认。
- 返回 `-4` 表示长度超过 4096，没有写入或冲刷任何数据。
- 返回 `-3` 表示写入或冲刷失败。可能已经发出部分数据，不能直接重发整块。

适配器只连接 `127.0.0.1`。每次底层冲刷的超时为 3 秒，一次调用可能触发多次冲刷。[回环示例](../../Tests/fixtures/platform87-net.ac)的成功输出为 `0`。

```powershell
lake exe accord --allow Net --host stdlib/hosts/windows.c --native Tests/fixtures/platform87-net.ac
```

## 测量经过的时间

[`std.platform.time`](../../stdlib/platform/time.ac) 提供 `time_monotonic_ms()`，需显式授权 `--allow Time`。Windows 适配器返回 `GetTickCount64()` 的 `u64` 毫秒读数。可用同一系统启动期内的两个读数相减。相邻读数可能相同，不适合作为日期时间或唯一编号。[示例](../../Tests/fixtures/platform87-time.ac)还需要 `IO` 来打印读数。

```powershell
lake exe accord --allow Time --allow IO --host stdlib/hosts/windows.c --native Tests/fixtures/platform87-time.ac
pwsh -NoProfile -File Tests/Checks/CheckPlatform87.ps1
```

[专项测试](../../Tests/Checks/CheckPlatform87.ps1)只在临时目录操作测试文件，网络仅用本机动态回环端口。它独立读回复制结果，核对目录扩容后的名称和类型，在写端关闭前检查 TCP 尾部数据，并用进程外采样和超过 32 位的固定值分别验证时钟单位和传递宽度。
