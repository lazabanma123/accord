# 实验与复现

先按[构建说明](../README.md#构建与验证)准备工具。下列命令均在仓库根目录执行。只测资源检查器不需要外部项目。原生对照使用 Windows x64、PowerShell 7.4+、VS C++ 工具和 Windows SDK，在 x64 Developer PowerShell 中运行。历史环境为 Lean 4.36.0 自带的 Clang 23.1.1、C11、`-O2` 和 LLD。`.cjs` 脚本另用 Node.js 24。

## 标准库迁移

[HTTP 和音频对照](stdlib/README.md)使用外部 G4 源文件，对比手写代码与标准库的输出、代码量和计时。只用离线输入。

## 单仓基准

```powershell
lake build accord checkBench checkNames
lake exe checkBench
lake exe checkNames
```

[checkBench](Check.lean) 测不同规模的检查成本。[checkNames](CheckNames.lean) 在同一个程序里对照原始名字查找和索引实现，包括应拒绝的资源泄漏。输出是预热后五次测量的每块中位纳秒数。只验结果可运行 `lake exe checkNames --check`。

```powershell
$after = (Resolve-Path .lake/build/bin/accord.exe).Path
$d = (New-Item -ItemType Directory -Path (Join-Path $env:TEMP ([guid]::NewGuid().ToString()))).FullName
pwsh -NoProfile -File bench/Run.ps1 -OutDir "$d/base" -Rounds 1
```

[Run.ps1](Run.ps1) 用 [derive](../examples/derive.ac)、[Cells](Cells.ac) 和[手写 C](Cells.c) 核对输出、构建和堆审计。预期输出分别为 `42`、`783446508` 和 `783446508`。一轮适合自检，默认五轮。`summary.json` 保存环境、文件摘要、分配与统计，`samples.csv` 保存计时样本。每次给脚本指定尚不存在的输出目录，涉及 `--build` 时与系统临时目录同卷。

历史结果中的 `godhood` 已随扩展迁出。两者都输出 `42`，工作负载不同，耗时不能直接横比。

## 两版编译器对照

另在旧版仓库根目录（早期版本用 `formal` 目录）执行 `lake build accord`，将其 `.lake/build/bin/accord.exe` 的绝对路径赋给 `$before`。回到新仓库根目录，沿用上面的 `$after` 和 `$d`。例如对照最后一组 Cells 和 G4，旧版为 `88b613b`，新版为 `e3548d4`。

```powershell
node bench/FrontendCompare.cjs $before $after 10 > "$d/frontend.json"
pwsh -NoProfile -File bench/CellsCompare.ps1 -Before $before -After $after -OutDir "$d/cells" -Rounds 30
pwsh -NoProfile -File bench/CellsCompare.ps1 -Before $before -After $after -OutDir "$d/int" -IntegerScan
pwsh -NoProfile -File bench/CellsCompare.ps1 -Before $before -After $after -OutDir "$d/long" -LongIntegerScan
```

[CellsCompare](CellsCompare.ps1) 交错运行两版输出和手写 C。Cells 扫描 768 和 12288 次，长组在循环结束后统一取余，得到 `579154054`。[整数扫描](IntegerScan.ac) 另含[受检和无检查两版 C](IntegerScan.c)，32768 和 524288 次扫描应得到 `69204992` 和 `1075837952`。

[FrontendCompare.cjs](FrontendCompare.cjs) 在相同源码和标准库下对照检查与 C11 发射。四份程序覆盖嵌套循环、类型函数、宏和密集向量。两版分别预热一次，随后逐轮交替先后次序。每次都要求成功并核对两个输出流的 SHA-256 摘要，适合预期输出不变的整理。JSON 记录程序、编译器摘要、每轮毫秒数及中位数。用时包含新进程启动与管道传输，不含 Clang 编译、生成物执行或增量会话。

## 外部工程回放

下列工程与留存输入由本机提供，未随本仓库分发。仅使用可信副本，脚本会编译、执行其中的 C 宿主。`$projects` 指向包含各批目录的父目录。

本版编译器按[标准库目录](../stdlib/README.md)解析导入。回放早期 G4 项目时，在副本中把 `.ac` 和 `.ach` 改为括号调用、括号模式和 `.try!()`，再按目录更新导入路径，包括脚本读取的辅助源码。[标准库迁移对照](stdlib/README.md)单独校验调用语法已迁移、导入名未修改的副本。两版编译器需要不同语法或路径时，分别使用对应版本的输入和回放脚本。原始样本的哈希只适用于未迁移的输入。

```powershell
$projects = '../accord-project-calls'
$sql = "$projects/G4Batch3-v2/verified-51"
pwsh -NoProfile -File bench/G4Replay.ps1 -Projects $projects -Before $before -After $after -OutDir "$d/g4"
```

[G4Replay](G4Replay.ps1) 默认只验功能。加 `-Rounds 16` 或 `-Rounds 24` 并换新目录可采样。需要以下[输入](results/82-inputs.csv)。

- `G4Batch3-v2/mini-sql` 的 `src` 和 `host.c`，以及 `verified-51/mini-sql` 下的 `scan.sql`、`batch/out/table.bin`、`numbers/edge/read.sql` 和 `numbers/{edge,large}/legacy.bin`。检查 128 条查询、浮点边界和 `OverflowSum` 时旧表与旧结果不变。
- `G4Batch4/audio-dsp` 的 `src`、`host.c`、`abi.h`，以及 `G4Batch4/parallel-raytracer` 的 `src` 和 `clock.c`。校验离线 96000 帧 WAV、8 路 80×60 软影 BMP 和 NaN 参数拒绝。三个工程均核对退出码、输出、文件摘要及残留文件。

其他专项可单独选择。

| 目标 | 从仓库根目录运行 | 输入和限制 |
| --- | --- | --- |
| SQL 单路和八路 | `pwsh -File bench/SqlTransfers.ps1 -SqlRun $sql -Before $before -After $after -OutDir "$d/sql" -Rounds 5 -CountRefs` | 还需 `$sql/mini-sql/scan.tsv`。引用计数另编译插桩版。 |
| SQL 查询数量和共享条件 | `pwsh -File bench/Run.ps1 -SqlRun $sql -OutDir "$d/base-sql"`，再分别运行 `bench/SqlScaling.ps1` 和 `bench/SqlPredicates.ps1` | 两者均传 `-RunDir "$d/base-sql"` 和独立的 `-OutDir`，保持同一 CLI。 |
| 增量生成与原生构建 | `node bench/Incremental.cjs --projects $projects --rounds 5`，另加 `--native` 测完整 EXE | `G4Batch5/mini-http/src` 和同批 `bench/route.ac`，`G4Batch6/live-synth/src` 和同批 `bench/key.c`。EXE 只测 HTTP 路由。不需要网络或音频设备。 |
| 光栅首帧和向量容量 | `node bench/ProfileRaster.cjs --out "$d/raster"`，`node bench/CheckVectorSpace.cjs $batchOut "$d/space"` | 前者默认读取相邻 `accord-project` 的 `G4Batch4/tiny-renderer` 及 `tiny-renderer/out/scene.bmp`。后者需设置 `$env:LEAN_ROOT = (& lean --print-prefix)`，`$batchOut` 必须是外部 `G4Batch4/test.ps1` 的完整输出，含插桩所需的旧版 C 测点。 |

## 历史样本

下列提交号来自整理前的开发仓库。当前仓库的初始版本以 `e3548d4` 为基础，未包含旧 Git 对象。重跑历史对照需要另备对应的源码或工具。

[原始数据目录](results/)保留各组样本编号。统计耗时取正式轮中位数，排除第 0 轮。`ms` 为毫秒，[进程计时](Sample.cs)包含启动。`renderMs` 仅计宿主渲染区间。`emit` 已含检查，`build` 又包含多个阶段，各列不可相加。峰值工作集与[审计](HeapAudit.h)统计的堆请求字节分开解读。

复现版本对照时，71–82 组的新版提交依次为 `eb45ca2`、`df0f166`、`4f04135`、`a23c9d0`、`d149765`、`ab7431c`、`90118fc`、`d741d88`、`88b613b`、`d368bb1`、`9720b3c`、`e3548d4`。72–81 组默认和上一组比较，76 组旧版为 `bd5d283`。82 组直接与 79 组比较。

| 样本 | 测量范围与复现边界 |
| --- | --- |
| [53](results/53-samples.csv)、[57](results/57-samples.csv)、[堆](results/57-heap.csv)、[SQL](results/57-sql.csv) | `Run.ps1` 和 SQL 专项。原版 `6fd73bd`，第四批原版 `df561d0`，复测 `55b7ebb`。第四批完整场景另需外部总控与原始媒体。 |
| [清理代码拆分](results/56-ablation.csv)、[串行覆盖](results/73-writes.csv)、[循环探针](results/75-checks.csv) | 专项对照。第一组在 `df561d0` 生成的 C 副本中单独拆出 `ac_drop_record`。第二组用 [Overwrites](Overwrites.ac)，含中间原型。第三组运行 `bench/CellsChecks.ps1 -Inputs $paired -OutDir "$d/checks" -Rounds 22`，`$paired` 必须是 `a23c9d0` 与 `d149765` 的 CellsCompare 输出，脚本校验三个长组 C 文件的摘要。 |
| [增量 C](results/65-samples.csv)、[增量 EXE](results/65-native.csv)、[名字检查](results/71-names.csv) | `Incremental.cjs` 比较普通与常驻进程，含进程启动差异。名字检查单独用 `checkNames`。 |
| [72](results/72-samples.csv)、[73](results/73-samples.csv)、[74](results/74-sql.csv) | `SqlTransfers.ps1`，同一张表和同一批查询。 |
| `74-cells` 至 [82-cells](results/82-cells.csv)、`77-integer` 至 `79-integer`、`78-long` 和 [79-long](results/79-long.csv) | `CellsCompare.ps1` 三种模式，文件名对应实验组。每组基线不同，不能跨组累乘加速比。 |
| [输入](results/82-inputs.csv)、[构建](results/82-builds.csv)、[汇编](results/82-asm.csv)、[首测](results/82-samples.csv)、[复测](results/82-repeat.csv) | `G4Replay.ps1`。首测未记录 `renderMs`。汇编另用同样的 Clang 参数把 `-c` 换为 `-S`，按 `^\s+j(?!mp)` 数条件跳转。调用点与跳转均为静态计数。三个项目命中新规则，实际运行未显示稳定的整体加速。 |
