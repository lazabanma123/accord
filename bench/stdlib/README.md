# G4 标准库迁移对照

用同一份 Accord CLI 编译两套应用源码，比较手写辅助函数和标准库实现。脚本只读外部 G4 文件，把源码副本、生成的 C、可执行文件和验证结果写入新目录。请求走命令行参数，音频写入离线 WAV，无需网络或音频设备。

## 复现

先按[仓库构建说明](../../README.md)准备 CLI。需要 Windows x64、PowerShell 7.4+、Visual Studio C++ 工具和 Windows SDK。请在仓库根目录的 x64 Developer PowerShell 中执行。

```powershell
$d = Join-Path $env:TEMP ([guid]::NewGuid().ToString())
pwsh -NoProfile -File bench/stdlib/Replay.ps1 -Projects ../accord-project-calls -OutDir $d -Rounds 8
```

省略 `-Rounds` 仅核对行为。可用 `-Cli` 指定另一份支持这些标准库模块的编译器。每次选择尚不存在的输出目录。脚本用项目工具链内的 Clang 和 LLD 编译 C11，开启 `-O2`。

外部输入未随仓库分发。[文件清单](inputs.csv)列出相对 `-Projects` 的路径，`sha256` 记录原始输入，`callsSha256` 记录本版所需副本。请在副本中把 `.ac` 的函数、构造器和类型应用改用括号，模式改为 `Some(x)` 等写法，错误传播改为 `.try!()`。保留原导入名，文件采用 UTF-8 和 LF，C 文件保持原样。脚本校验副本字节摘要，若使用原始资料请切换至语法迁移前版本回放。只使用可信副本，脚本会编译并运行其中的 C 客户端。两个版本分别在副本中把 `std.vec` 和 `std.bytes` 迁移到目前的导入路径。

## 比较的工作

| 项目 | 两版共同工作 | 标准库版的改动 |
| --- | --- | --- |
| G4Batch5/mini-http | 原项目的 `protocol.ac` 和同一份[离线入口](http.ac)，循环 1,024 次解析健康请求、生成响应头和 JSON，仅输出最后一份响应 | 用 [text.ac](text.ac) 替换原辅助模块，保留全部 35 个字面量，用 `Str` 替换协议代码的 `Text`，复用 `std.text.string`、`std.text.utf8` 和 `std.text.fmt` |
| G4Batch4/audio-dsp | 完整的 `dsp.ac` 导出链和原始 C 客户端，按每块 256 帧、增益 2 离线渲染 96,000 帧 | 只替换 [precision.ac](precision.ac)，同一组调用点改用 `num.round_f32` 和 `num.from_i32`，保留原图的每个单精度舍入位置 |

HTTP 对照逐字节核对末次响应，包括 CRLF、长度 50 和十进制的最大 `u64`。额外检查 `POST /echo` 的长度 65536 被接受、65537 被拒绝。音频逐次核对[历史 G4 回放](../G4Replay.ps1)固定的 WAV 摘要，另测 NaN 增益被拒绝且不生成文件。

## 读结果

- `builds.csv` 记录编译器及产物摘要。代码量排除空行、独占整行的注释、HTTP 测试入口、C 客户端与标准库本身。`helperLines` 只统计被替换模块，`projectLines` 统计所选项目的应用源码。HTTP 的范围仅含协议与文本模块。
- `hexTokens` 统计辅助模块中十六进制数的出现次数。可以对照输出目录中的 `before/src` 与 `after/src` 阅读实际差异，例如旧的 `Text(0x20544547, 0x00, 0x00, 4)` 现在写成 `"GET "`。该计数只反映应用代码中可见的编码细节，不能量化读者的理解速度。
- `samples.csv` 的第 0 轮包含验收和预热，不计入时间。后续轮次交替先运行新版和旧版。使用 [Sample.cs](../Sample.cs) 记录独立进程耗时 `ms`，含启动和输入输出。只有音频另有宿主计时 `renderMs`，排除初始化和文件写入。正轮数时 `summary.csv` 给出各组中位毫秒数。

本组只验证选定路径。网络收发、内存不足时的行为以及完整浮点值域不在测量内。HTTP 原代码只折叠输入一侧的 ASCII 大写，标准库折叠两侧。本组协议比对所用的目标字段名均为小写。

## 一次八轮回放的结果

Windows x64 上，两版 HTTP 响应逐字节一致，音频的 96,000 帧 WAV 摘要一致。表中从手写版到标准库版，时间为独立进程耗时中位数。

| 样本 | 选取的应用代码行数 | 其中辅助模块行数 | 耗时（ms） |
| --- | ---: | ---: | ---: |
| mini-http 协议和文本 | 285 → 234 | 121 → 70 | 24.65 → 24.76 |
| audio-dsp 离线导出 | 391 → 379 | 15 → 3 | 39.74 → 40.44 |

音频单独渲染的中位数从 19.17 ms 变为 19.87 ms。两个样本的应用代码都缩短了。这次测量没有观察到提速，细小的时间差需要在目标机器上复测。
