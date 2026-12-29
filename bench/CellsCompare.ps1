#requires -Version 7.4
# 在仓库根目录下运行。使用新输出目录，默认对照 Cells 的两档输入，-IntegerScan 另比带溢出检查与不带检查的手写 C。
param(
    [Parameter(Mandatory)][string]$Before,
    [Parameter(Mandatory)][string]$After,
    [Parameter(Mandatory)][string]$OutDir,
    [ValidateRange(1,99)][int]$Rounds = 9,
    [switch]$IntegerScan,
    [switch]$LongIntegerScan
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
if (!$IsWindows -or [Runtime.InteropServices.RuntimeInformation]::ProcessArchitecture -ne 'X64') {
    throw '需要 Windows x64'
}
if (!$env:INCLUDE -or !$env:LIB) {
    $finder = "${env:ProgramFiles(x86)}/Microsoft Visual Studio/Installer/vswhere.exe"
    $vs = & $finder -latest -products '*' -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath
    if ($LASTEXITCODE -or !$vs) { throw '需要 VS C++ 工具和 Windows SDK' }
    & "$vs/Common7/Tools/Launch-VsDevShell.ps1" -Arch amd64 -HostArch amd64 -SkipAutomaticLocation | Out-Null
}
Add-Type -Path './bench/Sample.cs'
$lean = & lean --print-prefix
if ($LASTEXITCODE -or !$lean) { throw '找不到项目指定的 Lean' }
$flags = @('-std=c11','-pedantic-errors','-Wall','-Wextra','-Werror','-O2',
    '--target=x86_64-pc-windows-msvc','-isystem',"$lean/include/clang")
$compilers = @{
    before = (Resolve-Path -LiteralPath $Before).Path
    after = (Resolve-Path -LiteralPath $After).Path
}
$dest = (New-Item -ItemType Directory -Path $OutDir).FullName
$names = 'before','after','hand'
$passes = 768,12288
$expected = @{768='783446508'; 12288='579154054'}

function Edit-CellsSource([string]$Source, [string]$From, [string]$To) {
    if ($Source.Split($From, [StringSplitOptions]::None).Count -ne 2) { throw "替换位置不唯一 $From" }
    $Source.Replace($From, $To)
}

if ($IntegerScan -or $LongIntegerScan) {
    $names = 'before','after','checked','hand'
    $count = if ($LongIntegerScan) { 524288 } else { 32768 }
    $passes = @($count)
    $expected = @{32768='69204992'; 524288='1075837952'}
    foreach ($ext in 'ac','c') {
        $source = "./bench/IntegerScan.$ext"
        $destFile = "$dest/$count.$ext"
        if (!$LongIntegerScan) {
            Copy-Item -LiteralPath $source -Destination $destFile
            continue
        }
        $src = Get-Content -LiteralPath $source -Raw
        $src = Edit-CellsSource $src 'pass < 32768' "pass < $count"
        $src = Edit-CellsSource $src '2048 * 32768' "2048 * $count"
        $src = Edit-CellsSource $src '69204992' $expected[$count]
        Set-Content -LiteralPath $destFile -Value $src -Encoding utf8NoBOM -NoNewline
    }
} else {
    # main 只接受 i32。长组总和为 12579154138，两边只在循环外取模一次，再由 Accord 转为 i32。
    foreach ($ext in 'ac','c') {
        Copy-Item -LiteralPath "./bench/Cells.$ext" -Destination "$dest/768.$ext"
        $src = Get-Content -LiteralPath "$dest/768.$ext" -Raw
        $src = Edit-CellsSource $src '768 updates. Expected checksum: 783446508' '12288 updates. Expected checksum: 579154054'
        $src = Edit-CellsSource $src 'pass < 768' 'pass < 12288'
        if ($ext -eq 'ac') {
            $src = Edit-CellsSource $src 'as_overflow(i32, total);' 'as_overflow(i32, total % 1000000007);'
        } else {
            $src = Edit-CellsSource $src 'printf("%" PRId64 "\n", total);' 'printf("%" PRId64 "\n", total % INT64_C(1000000007));'
        }
        Set-Content -LiteralPath "$dest/12288.$ext" -Value $src -Encoding utf8NoBOM -NoNewline
    }
}

$builds = foreach ($n in $passes) {
    foreach ($name in $names) {
        $stem = "$dest/$name-$n"
        $cliHash = $null
        $defines = @()
        if ($name -in 'hand','checked') {
            if ($name -eq 'checked') { $defines = @('-DCHECKED') }
            Copy-Item -LiteralPath "$dest/$n.c" -Destination "$stem.c"
        } else {
            $cli = $compilers[$name]
            $cliHash = (Get-FileHash -LiteralPath $cli).Hash
            & $cli --emit-c "$dest/$n.ac" > "$stem.c"
            if ($LASTEXITCODE -or (Get-FileHash -LiteralPath $cli).Hash -ne $cliHash) { throw "生成 C 失败或 CLI 变化 $stem" }
        }
        & "$lean/bin/clang.exe" @flags @defines -c "$stem.c" -o "$stem.obj"
        if ($LASTEXITCODE) { throw "编译失败 $stem ($LASTEXITCODE)" }
        & "$lean/bin/lld.exe" -flavor link /nologo /defaultlib:libcmt /defaultlib:oldnames "/out:$stem.exe" "$stem.obj"
        if ($LASTEXITCODE) { throw "链接失败 $stem ($LASTEXITCODE)" }
        [pscustomobject]@{
            variant=$name; passes=$n; compilerSHA256=$cliHash
            cSHA256=(Get-FileHash -LiteralPath "$stem.c").Hash
            exeSHA256=(Get-FileHash -LiteralPath "$stem.exe").Hash
        }
    }
}
$builds | Export-Csv -LiteralPath "$dest/builds.csv"

# 交错各版本和负载，每轮轮换起点。第 0 轮每项各预热一次，也验证输出。
$samples = foreach ($round in 0..$Rounds) {
    foreach ($i in 0..($names.Count * $passes.Count - 1)) {
        $name = $names[($round+$i) % $names.Count]
        $n = $passes[($round+$i) % $passes.Count]
        $p = [AccordSample]::Run($dest, "$dest/$name-$n.exe", [string[]]@(), 0)
        $text = [Text.Encoding]::UTF8.GetString($p.Output)
        if ($p.Exit -or $p.Error -or $text -cne ($expected[$n] + "`r`n")) {
            throw "$name passes=$n round=$round exit=$($p.Exit) stdout=$text stderr=$($p.Error)"
        }
        [pscustomobject]@{
            variant=$name; passes=$n; round=$round; ms=$p.Milliseconds
            peakWorkingSet=$p.PeakBytes; checksum=$text.Trim()
        }
    }
}
$samples | Export-Csv -LiteralPath "$dest/samples.csv"
$stats = foreach ($bucket in $samples | Where-Object round -GT 0 | Group-Object variant,passes) {
    $group = $bucket.Group
    $ms = @($group.ms | Sort-Object)
    [pscustomobject]@{
        variant=$group[0].variant; passes=$group[0].passes; rounds=$Rounds
        medianMs=($ms[($Rounds - 1) -shr 1] + $ms[$Rounds -shr 1]) / 2
        minMs=$ms[0]; maxMs=$ms[-1]; checksum=$group[0].checksum
    }
}
$stats | Export-Csv -LiteralPath "$dest/summary.csv"
$stats | Format-Table -AutoSize
