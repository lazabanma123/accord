#requires -Version 7.4
# 在仓库根目录下运行。两版 CLI 编译同一份未改动的第三批源码，轮换顺序测量独立进程。
param(
    [Parameter(Mandatory)][string]$Before,
    [Parameter(Mandatory)][string]$After,
    [Parameter(Mandatory)][string]$OutDir,
    [ValidateRange(1,31)][int]$Rounds = 3,
    [switch]$CountRefs,
    [string]$SqlRun = '../accord-project/G4Batch3-v2/verified-51'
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
$compilers = [ordered]@{
    before = (Resolve-Path -LiteralPath $Before).Path
    after = (Resolve-Path -LiteralPath $After).Path
}
$project = (Resolve-Path -LiteralPath "$SqlRun/../mini-sql").Path
$baseline = (Resolve-Path -LiteralPath "$SqlRun/mini-sql").Path
$dest = (New-Item -ItemType Directory -Path $OutDir).FullName
Copy-Item -LiteralPath "$project/src" -Destination $dest -Recurse
Copy-Item -LiteralPath "$project/host.c","$baseline/scan.sql","$baseline/batch/out/table.bin" -Destination $dest
$tableHash = '0C7ADED550C3A6FE3AF8E837B208B00CE7121761325B99D146BA7020E78E5F47'
$scanHash = 'ECC5524CFD85FF4E879BA41D1F3D32EC6FAB9145F49607812300BE1B3B1C90FC'
$resultHash = '174B31CC6C5D1DB756D160267C27727E2CBAD074019F89D602A878704601449F'
function Confirm-SqlFile([string]$Path, [string]$Digest) {
    if ((Get-FileHash -LiteralPath $Path).Hash -ne $Digest) { throw "文件与基线不符 $Path" }
}
Confirm-SqlFile "$dest/table.bin" $tableHash
Confirm-SqlFile "$dest/scan.sql" $scanHash
Confirm-SqlFile "$baseline/scan.tsv" $resultHash

# 与 Run.ps1 的 plain 口径一致。保留两个翻译单元，避免 --build 跨目录发布时依赖硬链接。
$lean = & lean --print-prefix
if ($LASTEXITCODE -or !$lean) { throw '找不到项目指定的 Lean' }
$flags = @('-std=c11','-pedantic-errors','-Wall','-Wextra','-Werror','-O2',
    '--target=x86_64-pc-windows-msvc','-isystem',"$lean/include/clang")
function Build-Sql([string]$Stem) {
    & "$lean/bin/clang.exe" @flags -c "$Stem.c" -o "$Stem.obj"
    if ($LASTEXITCODE) { throw "编译失败 $Stem ($LASTEXITCODE)" }
    & "$lean/bin/lld.exe" -flavor link /nologo /defaultlib:libcmt /defaultlib:oldnames "/out:$Stem.exe" "$Stem.obj"
    if ($LASTEXITCODE) { throw "链接失败 $Stem ($LASTEXITCODE)" }
}
$builds = foreach ($name in $compilers.Keys) {
    $cli = $compilers[$name]
    $hash = (Get-FileHash -LiteralPath $cli).Hash
    $stem = "$dest/$name"
    & $cli --allow IO --allow Thread --host "$dest/host.c" --emit-c "$dest/src/main.ac" > "$stem.c"
    if ($LASTEXITCODE) { throw "生成 C 失败 $name ($LASTEXITCODE)" }
    Confirm-SqlFile $cli $hash
    Build-Sql $stem
    [pscustomobject]@{
        variant=$name; compiler=$cli; compilerSHA256=$hash
        cSHA256=(Get-FileHash -LiteralPath "$stem.c").Hash
        exeSHA256=(Get-FileHash -LiteralPath "$stem.exe").Hash
    }
}
$builds | Export-Csv -LiteralPath "$dest/builds.csv"

# 轮次 0 仅预热。每个样本的工作目录只放原始数据表，避免沿用上次结果。
$jobs = foreach ($n in 1,8) {
    foreach ($name in $compilers.Keys) { [pscustomobject]@{ variant=$name; threads=$n } }
}
$samples = foreach ($round in 0..$Rounds) {
    if ($round -gt 1) { [array]::Reverse($jobs) }
    foreach ($job in $jobs) {
        $n = $job.threads
        $name = $job.variant
        $work = (New-Item -ItemType Directory -Path "$dest/$name-$n-$round").FullName
        $null = New-Item -ItemType Directory -Path "$work/out"
        Copy-Item -LiteralPath "$dest/table.bin" -Destination "$work/out"
        Confirm-SqlFile "$work/out/table.bin" $tableHash
        $p = [AccordSample]::Run($work,"$dest/$name.exe",[string[]]@('load','../scan.sql'),$n)
        if ($p.Exit -or $p.Error -or [Text.Encoding]::UTF8.GetString($p.Output) -cne "threads=$n`n") {
            throw "执行失败 $work exit=$($p.Exit) $($p.Error)"
        }
        Confirm-SqlFile "$dest/scan.sql" $scanHash
        Confirm-SqlFile "$work/out/table.bin" $tableHash
        Confirm-SqlFile "$work/out/results.tsv" $resultHash
        if (Get-ChildItem -LiteralPath "$work/out" -Filter '*.part') { throw "残留临时文件 $work" }
        Write-Host "$round/$Rounds $name threads=$n $($p.Milliseconds) ms"
        [pscustomobject]@{ variant=$name; threads=$n; round=$round; ms=$p.Milliseconds; peakWorkingSet=$p.PeakBytes; exit=$p.Exit }
    }
}
$samples | Export-Csv -LiteralPath "$dest/samples.csv"
$stats = foreach ($bucket in $samples | Where-Object round -GT 0 | Group-Object variant,threads) {
    $group = $bucket.Group
    $ms = @($group.ms | Sort-Object)
    $median = ($ms[($Rounds - 1) -shr 1] + $ms[$Rounds -shr 1]) / 2
    [pscustomobject]@{ variant=$group[0].variant; threads=$group[0].threads; rounds=$Rounds; medianMs=$median; minMs=$ms[0]; maxMs=$ms[-1] }
}
$stats | Export-Csv -LiteralPath "$dest/summary.csv"
$stats | Format-Table -AutoSize

# 只在普通版计时结束后，另外编译带原子计数的副本。覆盖子记录递归释放。
if ($CountRefs) {
    $counts = foreach ($name in $compilers.Keys) {
        $code = Get-Content -LiteralPath "$dest/$name.c" -Raw
        $inc = '#define AC_INC(p) _InterlockedIncrement64(&(p)->refs)'
        $dec = '#define AC_DEC(p) _InterlockedDecrement64(&(p)->refs)'
        $end = 'return (int)answer;'
        foreach ($mark in $inc,$dec,$end) {
            if ($code.Split($mark, [StringSplitOptions]::None).Count -ne 2) { throw "插桩位置不唯一 $mark" }
        }
        $code = $code.Replace($inc, "static ac_refcount incs, decs;`n" +
            '#define AC_INC(p) (_InterlockedIncrement64(&incs), _InterlockedIncrement64(&(p)->refs))')
        $code = $code.Replace($dec,
            '#define AC_DEC(p) (_InterlockedIncrement64(&decs), _InterlockedDecrement64(&(p)->refs))')
        $code = $code.Replace($end,'fprintf(stderr, "inc=%lld dec=%lld\n", incs, decs); ' + $end)
        $stem = "$dest/$name-count"
        Set-Content -LiteralPath "$stem.c" -Value $code -Encoding utf8NoBOM
        Build-Sql $stem
        $work = (New-Item -ItemType Directory -Path $stem).FullName
        $null = New-Item -ItemType Directory -Path "$work/out"
        Copy-Item -LiteralPath "$dest/table.bin" -Destination "$work/out"
        $p = [AccordSample]::Run($work,"$stem.exe",[string[]]@('load','../scan.sql'),1)
        if ($p.Exit -or [Text.Encoding]::UTF8.GetString($p.Output) -cne "threads=1`n" -or
            $p.Error.Trim() -notmatch '^inc=(\d+) dec=(\d+)$') { throw "计数失败 $name $($p.Error)" }
        Confirm-SqlFile "$work/out/results.tsv" $resultHash
        Confirm-SqlFile "$work/out/table.bin" $tableHash
        [pscustomobject]@{ variant=$name; inc=[long]$Matches[1]; dec=[long]$Matches[2] }
    }
    $counts | Export-Csv -LiteralPath "$dest/counts.csv"
    $counts | Format-Table -AutoSize
}
