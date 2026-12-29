#requires -Version 7.4
# 在仓库根目录下运行 pwsh -NoProfile -File bench/Run.ps1。-SqlRun 指向第三批复验的输出目录。
param(
    [ValidateRange(1, 99)][int]$Rounds = 5,
    [string]$SqlRun,
    [string]$OutDir = "$PSScriptRoot/../.lake/bench/$([IO.Path]::GetRandomFileName())"
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
if (!$IsWindows -or [Runtime.InteropServices.RuntimeInformation]::ProcessArchitecture -ne 'X64') {
    throw '这套测量使用 Windows x64 的进程峰值和链接参数'
}
$root = (Resolve-Path "$PSScriptRoot/..").Path
if ($PWD.Path -ne $root) { throw '请进入仓库根目录运行' }
if (!$env:INCLUDE -or !$env:LIB) {
    $finder = "${env:ProgramFiles(x86)}/Microsoft Visual Studio/Installer/vswhere.exe"
    $vs = & $finder -latest -products '*' -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath
    if (!$vs) { throw '需要 VS C++ 工具和 Windows SDK' }
    & "$vs/Common7/Tools/Launch-VsDevShell.ps1" -Arch amd64 -HostArch amd64 -SkipAutomaticLocation | Out-Null
}
$ac = (Resolve-Path '.lake/build/bin/accord.exe').Path
$lean = & lean --print-prefix
if ($LASTEXITCODE) { throw '找不到项目指定的 Lean' }
$cc = (Resolve-Path "$lean/bin/clang.exe").Path
$ld = (Resolve-Path "$lean/bin/lld.exe").Path
$flags = @('-std=c11','-pedantic-errors','-Wall','-Wextra','-Werror','-O2',
    '--target=x86_64-pc-windows-msvc','-isystem',"$lean/include/clang")
$link = @('-flavor','link','/nologo','/defaultlib:libcmt','/defaultlib:oldnames')
$run = (New-Item -ItemType Directory -Path $OutDir).FullName
Write-Host "输出目录 $run"
Add-Type -Path "$PSScriptRoot/Sample.cs"
$measurements = [Collections.Generic.List[object]]::new()
$heaps = [Collections.Generic.List[object]]::new()

function Get-BenchHash([string]$Path) {
    (Get-FileHash -LiteralPath $Path -Algorithm SHA256).Hash
}

function Invoke-BenchProcess($Dir, $Exe, [string[]]$Options, $Phase, $Round, $Name, $Threads = 0) {
    $p = [AccordSample]::Run($Dir, $Exe, $Options, $Threads)
    $row = [ordered]@{
        name = $Name; phase = $Phase; round = $Round; ms = $p.Milliseconds
        peakWorkingSet = $p.PeakBytes; exit = $p.Exit; threads = $Threads
        cwd = $Dir; exe = $Exe; args = $Options; stderr = $p.Error
        stdoutSHA256 = [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($p.Output))
    }
    $row | ConvertTo-Json -Compress | Add-Content -LiteralPath "$run/processes.jsonl" -Encoding utf8
    if ($Phase -ne 'probe' -and ($p.Exit -ne 0 -or ($Phase -ne 'audit' -and $p.Error))) {
        throw "$Name / $Phase / exit $($p.Exit) $($p.Error)"
    }
    if ($Round -gt 0) {
        $measurements.Add([pscustomobject]$row)
    }
    return $p
}

function Build-BenchBinary($Dir, $Name, $Stem, $Round) {
    $opts = $flags + @('-c',"$Stem.c",'-o',"$Stem.obj")
    if ($Stem -eq 'audit') { $opts += @('-include',"$PSScriptRoot/HeapAudit.h") }
    $null = Invoke-BenchProcess $Dir $cc $opts 'clang' $Round $Name
    $null = Invoke-BenchProcess $Dir $ld ($link + @("/out:$Stem.exe","$Stem.obj")) 'link' $Round $Name
}

function Test-BenchHeap {
    $dir = (New-Item -ItemType Directory -Path "$run/probe").FullName
    Copy-Item -LiteralPath "$PSScriptRoot/HeapProbe.c","$PSScriptRoot/HeapAudit.h" -Destination $dir
    Build-BenchBinary $dir 'probe' 'HeapProbe' -1
    $expected = @{
        normal = 'HEAP alloc=3 grow=2 free=3 peak=60 live=0 bytes=0'
        empty = 'HEAP alloc=0 grow=0 free=0 peak=0 live=0 bytes=0'
        leak = 'HEAP alloc=1 grow=0 free=0 peak=13 live=1 bytes=13'
    }
    foreach ($test in 'normal','empty','leak','unknown','resize') {
        $opts = @()
        if ($test -ne 'normal') { $opts += $test }
        $code = if ($test -in 'normal','empty') { 0 } else { 97 }
        $p = Invoke-BenchProcess $dir "$dir/HeapProbe.exe" $opts 'probe' -1 $test
        $valid = if ($expected.ContainsKey($test)) { $p.Error.Trim() -ceq $expected[$test] }
                 else { $p.Error.StartsWith('HEAP_INVALID ') }
        if ($p.Exit -ne $code -or !$valid) { throw "审计自检 $test 失败 $($p.Error)" }
    }
}

# 每份输入只在独立目录中工作。为每次 SQL 运行重建只带旧表的工作目录。
function New-BenchCase($Name, $Source, $Expected) {
    $dir = (New-Item -ItemType Directory -Path "$run/$Name").FullName
    $leaf = Split-Path -Leaf $Source
    Copy-Item -LiteralPath $Source -Destination $dir -Recurse
    [pscustomobject]@{
        Name = $Name; Dir = $dir; Source = "$dir/$leaf"; Expected = $Expected
        IsC = $leaf.EndsWith('.c'); Options = @(); HostArgs = @(); Threads = @(0)
    }
}

function Confirm-BenchFile($Path, $Hash) {
    if ((Get-BenchHash $Path) -ne $Hash) { throw "文件与基线不符 $Path" }
}

$tableHash = '0C7ADED550C3A6FE3AF8E837B208B00CE7121761325B99D146BA7020E78E5F47'
$resultsHash = '174B31CC6C5D1DB756D160267C27727E2CBAD074019F89D602A878704601449F'
function New-BenchSql($Evidence) {
    $old = (Resolve-Path "$Evidence/mini-sql").Path
    $project = (Resolve-Path "$Evidence/../mini-sql").Path
    $case = New-BenchCase 'sql' "$project/src" ''
    $case.Source += '/main.ac'
    $case.Threads = @(1,8)
    $case.Options = @('--allow','IO','--allow','Thread')
    $case.HostArgs = @('--host',"$($case.Dir)/host.c")
    Copy-Item -LiteralPath "$project/host.c","$old/scan.sql","$old/batch/out/table.bin" -Destination $case.Dir
    Confirm-BenchFile "$($case.Dir)/scan.sql" 'ECC5524CFD85FF4E879BA41D1F3D32EC6FAB9145F49607812300BE1B3B1C90FC'
    Confirm-BenchFile "$($case.Dir)/table.bin" $tableHash
    Confirm-BenchFile "$old/scan.tsv" $resultsHash
    return $case
}

function Build-BenchCase($Case) {
    $dir = $Case.Dir
    $name = $Case.Name
    if ($Case.IsC) { Copy-Item -LiteralPath $Case.Source -Destination "$dir/plain.c" }
    foreach ($round in 0..$Rounds) {
        if (!$Case.IsC) {
            $opts = $Case.Options + @('--check',$Case.Source)
            $check = Invoke-BenchProcess $dir $ac $opts 'check' $round $name
            if ([Text.Encoding]::UTF8.GetString($check.Output).Trim() -cne 'OK') { throw "$name check" }
            $opts = $Case.Options + $Case.HostArgs + @('--emit-c',$Case.Source)
            $emit = Invoke-BenchProcess $dir $ac $opts 'emit' $round $name
            $digest = [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($emit.Output))
            if ($round -eq 0) {
                [IO.File]::WriteAllBytes("$dir/plain.c", $emit.Output)
                $first = Get-BenchHash "$dir/plain.c"
            }
            if ($digest -ne $first) { throw "$name 的生成 C 在重复构建时变了" }
            # --build 已包含检查、生成、编译和链接。单独计时，防止把重叠步骤相加。
            $opts = $Case.Options + $Case.HostArgs + @('--build',"$dir/build$round.exe",$Case.Source)
            $null = Invoke-BenchProcess $dir $ac $opts 'build' $round $name
        }
        Build-BenchBinary $dir $name 'plain' $round
    }
    # 审计副本和普通版包含同一份源。包装入口只负责登记退出审计。
    $params = if ($Case.Threads[0]) { 'int argc, char **argv' } else { 'void' }
    $values = if ($Case.Threads[0]) { 'argc, argv' } else { '' }
    @"
#define main bench_original_main
#include "plain.c"
#undef main
int main($params) { bench_begin(); return bench_original_main($values); }
"@ | Set-Content -LiteralPath "$dir/audit.c" -Encoding utf8
    Build-BenchBinary $dir $name 'audit' -1
}

function Invoke-BenchCase($Case, $Threads, $Round) {
    $dir = $Case.Dir
    $name = $Case.Name
    $work = $dir
    $opts = @()
    $expected = $Case.Expected + "`r`n"
    if ($Threads) {
        $name += "-$Threads"
        $work = (New-Item -ItemType Directory -Path "$dir/$name-$Round").FullName
        $null = New-Item -ItemType Directory -Path "$work/out"
        Copy-Item -LiteralPath "$dir/table.bin" -Destination "$work/out"
        $opts = @('load','../scan.sql')
        $expected = "threads=$Threads`n"
    }
    $stem = 'plain'
    $phase = 'run'
    if ($Round -eq -2) { $stem = "build$Rounds"; $phase = 'verify-build' }
    if ($Round -eq -1) { $stem = 'audit'; $phase = 'audit' }
    $p = Invoke-BenchProcess $work "$dir/$stem.exe" $opts $phase $Round $name $Threads
    if ([Text.Encoding]::UTF8.GetString($p.Output) -cne $expected) { throw "$name 输出错误" }
    if ($Threads) {
        Confirm-BenchFile "$work/out/results.tsv" $resultsHash
        Confirm-BenchFile "$work/out/table.bin" $tableHash
        if (Get-ChildItem -LiteralPath "$work/out" -Filter '*.part') { throw "$name 遗留了临时文件" }
    }
    if ($phase -eq 'audit') {
        if ($p.Error.Trim() -cnotmatch '^HEAP alloc=(\d+) grow=(\d+) free=(\d+) peak=(\d+) live=0 bytes=0$') {
            throw "$name 审计错误 $($p.Error)"
        }
        if ($Matches[1] -ne $Matches[3]) { throw "$name 分配和释放不平衡" }
        $heaps.Add([pscustomobject]@{
            name = $name; alloc = [long]$Matches[1]; grow = [long]$Matches[2]
            free = [long]$Matches[3]; peakRequestedBytes = [long]$Matches[4]
        })
    }
}

function Get-BenchMedian([double[]]$Numbers) {
    [array]::Sort($Numbers)
    $mid = $Numbers.Count -shr 1
    if ($Numbers.Count % 2) { return $Numbers[$mid] }
    return ($Numbers[$mid - 1] + $Numbers[$mid]) / 2
}

$info = [ordered]@{
    start = [DateTimeOffset]::Now.ToString('o')
    version = (& git rev-parse HEAD)
    os = [Environment]::OSVersion.VersionString
    cpu = (Get-ItemPropertyValue 'HKLM:/HARDWARE/DESCRIPTION/System/CentralProcessor/0' -Name ProcessorNameString).Trim()
    logicalCores = [Environment]::ProcessorCount
    lean = (& lean --version); clang = (& $cc --version)[0]
    rounds = $Rounds; accordSHA256 = Get-BenchHash $ac
    auditSHA256 = Get-BenchHash "$PSScriptRoot/HeapAudit.h"
}
Test-BenchHeap
$cases = @(
    New-BenchCase 'godhood' "$root/examples/godhood.ac" '42'
    New-BenchCase 'cells' "$PSScriptRoot/Cells.ac" '783446508'
    New-BenchCase 'cells-c' "$PSScriptRoot/Cells.c" '783446508'
)
if ($SqlRun) { $cases += New-BenchSql $SqlRun }
$workloads = foreach ($case in $cases) {
    Write-Host "构建 $($case.Name)"
    Build-BenchCase $case
    foreach ($threads in $case.Threads) {
        [pscustomobject]@{ Case = $case; Threads = $threads }
    }
}
foreach ($task in $workloads) {
    if (!$task.Case.IsC) { Invoke-BenchCase $task.Case $task.Threads -2 }
}
# 先预热一次，正式样本交替正序、逆序。所有普通版结束后才执行插桩版。
foreach ($round in 0..$Rounds) {
    Write-Host "运行 $round/$Rounds"
    if ($round -gt 1) { [array]::Reverse($workloads) }
    foreach ($task in $workloads) { Invoke-BenchCase $task.Case $task.Threads $round }
}
foreach ($task in $workloads) { Invoke-BenchCase $task.Case $task.Threads -1 }
Confirm-BenchFile $ac $info.accordSHA256
Confirm-BenchFile "$PSScriptRoot/HeapAudit.h" $info.auditSHA256

$stats = foreach ($bucket in $measurements | Group-Object name, phase) {
    $group = $bucket.Group
    if ($group.Count -ne $Rounds) { throw "样本不完整 $($bucket.Name)" }
    $limits = $group.ms | Measure-Object -Minimum -Maximum
    [pscustomobject]@{
        name = $group[0].name; phase = $group[0].phase; samples = $group.Count
        medianMs = Get-BenchMedian $group.ms
        minMs = $limits.Minimum; maxMs = $limits.Maximum
        medianPeakBytes = Get-BenchMedian $group.peakWorkingSet
    }
}
$stats | Format-Table -AutoSize
$heaps | Format-Table -AutoSize
$files = foreach ($case in $cases) {
    foreach ($file in Get-ChildItem -LiteralPath $case.Dir -Recurse -File -Include '*.ac','*.c','*.exe','*.sql','*.bin','*.tsv') {
        [pscustomobject]@{ path = [IO.Path]::GetRelativePath($run,$file.FullName); sha256 = Get-BenchHash $file.FullName }
    }
}
$measurements | Select-Object name,phase,round,ms,peakWorkingSet |
    Export-Csv -LiteralPath "$run/samples.csv"
$info.end = [DateTimeOffset]::Now.ToString('o')
[ordered]@{ environment = $info; stats = $stats; audit = $heaps; files = $files } |
    ConvertTo-Json -Depth 6 | Set-Content -LiteralPath "$run/summary.json" -Encoding utf8
