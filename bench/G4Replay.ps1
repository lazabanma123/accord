#requires -Version 7.4
# 在仓库根目录下用可信的两版 CLI 和 G4 工程。-Rounds 0 仅验收，正数另测独立进程。
param(
    [Parameter(Mandatory)][string]$Before,
    [Parameter(Mandatory)][string]$After,
    [Parameter(Mandatory)][string]$OutDir,
    [ValidateRange(0,31)][int]$Rounds = 0,
    [string]$Projects = '../accord-project'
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
$lean = & lean --print-prefix
if ($LASTEXITCODE -or !$lean) { throw '找不到项目指定的 Lean' }
$flags = @('-std=c11','-pedantic-errors','-Wall','-Wextra','-Werror','-O2',
    '--target=x86_64-pc-windows-msvc','-isystem',"$lean/include/clang")
Add-Type -Path './bench/Sample.cs'
$compilers = [ordered]@{
    before = (Resolve-Path -LiteralPath $Before).Path
    after = (Resolve-Path -LiteralPath $After).Path
}
$dest = (New-Item -ItemType Directory -Path $OutDir).FullName
$third = "$Projects/G4Batch3-v2"
$sql = "$third/verified-51/mini-sql"
$fourth = "$Projects/G4Batch4"

function Confirm-ReplayFile($Path, $Hash) {
    if ((Get-FileHash -LiteralPath $Path).Hash -cne $Hash) { throw "文件与基线不符 $Path" }
}
function Copy-ReplayFile($Source, $Target, $Hash) {
    Copy-Item -LiteralPath $Source -Destination $Target
    Confirm-ReplayFile $Target $Hash
}

# 每个项目只取一份源码，两版使用同一输入。C 宿主仅查询线程数、读时钟或写离线 WAV。
foreach ($name in 'mini-sql','audio-dsp','parallel-raytracer') {
    $source = if ($name -eq 'mini-sql') { "$third/$name" } else { "$fourth/$name" }
    $dir = (New-Item -ItemType Directory -Path "$dest/$name").FullName
    Copy-Item -LiteralPath "$source/src" -Destination $dir -Recurse
}
Copy-ReplayFile "$third/mini-sql/host.c" "$dest/mini-sql/host.c" '1BF0475D11D30CA6310AA8D53446E699710FA53D7CD1C274EFEB67A228D786D2'
Copy-ReplayFile "$fourth/parallel-raytracer/clock.c" "$dest/parallel-raytracer/clock.c" '97A1BF4A84A0989F3AABC8F456002846C4CCA9DCAE87DA291DBD97EC24F35792'
Copy-ReplayFile "$fourth/audio-dsp/host.c" "$dest/audio-dsp/host.c" '528C10511DE971A4AFA88A71A02F95E364031B726CBBA410B89219EC7BF63D33'
Copy-ReplayFile "$fourth/audio-dsp/abi.h" "$dest/audio-dsp/abi.h" 'B8734B0DECFF0ACC5069BD0FFF5F747F8BF40A91821E2D919FB3FD5582A0D3CC'
Copy-ReplayFile "$sql/scan.sql" "$dest/scan.sql" 'ECC5524CFD85FF4E879BA41D1F3D32EC6FAB9145F49607812300BE1B3B1C90FC'
Copy-ReplayFile "$sql/numbers/edge/read.sql" "$dest/read.sql" '062EABB004515814E7ACFA6A878400974C492EAFBBE86465B8C3D0261FE40AA2'
$tables = @{
    scan = '0C7ADED550C3A6FE3AF8E837B208B00CE7121761325B99D146BA7020E78E5F47'
    edge = '8BDC961F3ABBE64B620F019FA921CED9F802DDEC4BB849AF2224809BCFFE2800'
    large = '236F48BC2FF582F683C72D08408ECB777BD77708907593633801EF338AD32AF9'
}
Copy-ReplayFile "$sql/batch/out/table.bin" "$dest/scan.bin" $tables.scan
foreach ($key in 'edge','large') { Copy-ReplayFile "$sql/numbers/$key/legacy.bin" "$dest/$key.bin" $tables[$key] }
$inputs = Get-ChildItem -LiteralPath $dest -File -Recurse | Get-FileHash
$inputs | Select-Object Algorithm,Hash,@{N='Path';E={[IO.Path]::GetRelativePath($dest,$_.Path).Replace('\','/')}} | Export-Csv -LiteralPath "$dest/inputs.csv"

function Write-ReplayCode($Cli, [string[]]$Options, $Path) {
    $p = [AccordSample]::Run($dest, $Cli, $Options, 0)
    if ($p.Exit -or $p.Error -or !$p.Output.Length) { throw "$Path 生成失败 $($p.Exit) $($p.Error)" }
    [IO.File]::WriteAllBytes($Path, $p.Output)
}

function Build-Replay($Project, $Variant) {
    $dir = "$dest/$Project"
    $bin = (New-Item -ItemType Directory -Path "$dir/$Variant").FullName
    $cli = $compilers[$Variant]
    $hash = (Get-FileHash -LiteralPath $cli).Hash
    $objs = @("$bin/main.obj")
    if ($Project -eq 'audio-dsp') {
        Write-ReplayCode $cli @('--emit-header',"$dir/src/dsp.ac") "$bin/dsp.h"
        Write-ReplayCode $cli @('--emit-lib',"$dir/src/dsp.ac") "$bin/main.c"
        & "$lean/bin/clang.exe" @flags -I $bin -c "$dir/host.c" -o "$bin/host.obj"
        if ($LASTEXITCODE) { throw "离线客户端编译失败 $bin" }
        $objs += "$bin/host.obj"
    } else {
        $adapter = if ($Project -eq 'mini-sql') { "$dir/host.c" } else { "$dir/clock.c" }
        Write-ReplayCode $cli @('--allow','IO','--allow','Thread','--host',$adapter,'--emit-c',"$dir/src/main.ac") "$bin/main.c"
    }
    Confirm-ReplayFile $cli $hash
    & "$lean/bin/clang.exe" @flags -c "$bin/main.c" -o "$bin/main.obj"
    if ($LASTEXITCODE) { throw "编译失败 $bin" }
    & "$lean/bin/lld.exe" -flavor link /nologo /defaultlib:libcmt /defaultlib:oldnames "/out:$bin/app.exe" @objs
    if ($LASTEXITCODE) { throw "链接失败 $bin" }

    # 只数生成过程中的静态调用点，排除前置运行库和枚举声明。快慢路径可能各占一项。
    $code = [IO.File]::ReadAllText("$bin/main.c")
    $start = [regex]::Match($code, '(?m)^static [^\r\n(]+\bac_(?:\w+_)?fn\d+\(')
    if (!$start.Success) { throw "未找到生成的过程 $bin" }
    $body = $code.Substring($start.Index)
    [pscustomobject]@{
        project=$Project; variant=$Variant
        checkedAdd=([regex]::Matches($body,'\bac_int_add\([^\r\n;]+?, AC_ADD\)')).Count
        checkedSub=([regex]::Matches($body,'\bac_int_sub\(')).Count
        checkedMul=([regex]::Matches($body,'\bac_int_mul\(')).Count
        wrapAdd=([regex]::Matches($body,'\bac_int_add\([^\r\n;]+?, AC_WRAP\)')).Count
        floatResult=([regex]::Matches($body,'\bac_float_result\(')).Count
        uncheckedFloat=([regex]::Matches($body,'\bac_float_unchecked\(')).Count
        floatDiv=([regex]::Matches($body,'\bac_float_div\(')).Count
        toFloat=([regex]::Matches($body,'\bac_i64_to_f64\(')).Count
        checkedInt=([regex]::Matches($body,'\bac_f64_to_i64\(')).Count
        uncheckedInt=([regex]::Matches($body,'\bac_i64_unchecked\(')).Count
        compilerSHA256=$hash; cSHA256=(Get-FileHash -LiteralPath "$bin/main.c").Hash
        exeSHA256=(Get-FileHash -LiteralPath "$bin/app.exe").Hash
    }
}

$builds = foreach ($project in 'mini-sql','audio-dsp','parallel-raytracer') {
    foreach ($variant in $compilers.Keys) { Build-Replay $project $variant }
}
$builds | Export-Csv -LiteralPath "$dest/builds.csv"
$builds | Format-Table project,variant,checkedAdd,wrapAdd,floatResult,uncheckedFloat,floatDiv,toFloat,checkedInt,uncheckedInt

# 固定 G4 第三批第 51 轮 SQL 结果和第四批离线 WAV、小幅软影 BMP。
$expected = @{
    scan = '174B31CC6C5D1DB756D160267C27727E2CBAD074019F89D602A878704601449F'
    edge = '2514CEF8832A429139FFF86F02E8650AEB5075185FCFA8F8D781D072BCF32FE7'
    large = 'A03F2386AE06B21109577020844DF367857B72C2FCCE384C1896FED98A89C82B'
    audio = 'BA6DF99F1AC1411025023A95F0AFB7207E3D5F37AF827641BDA1DAE176380E44'
    ray = '047F5520E9AFD898319B033894E8FD9E108825F36DF27B9E8E48B692D939D08A'
}
function Invoke-Replay($Project, $Variant, $Case, $Round, [string[]]$Options, $Exit, $Stdout, $Stderr, $Product) {
    $work = (New-Item -ItemType Directory -Path "$dest/$Case-$Variant-$Round").FullName
    if ($Project -eq 'mini-sql') {
        $null = New-Item -ItemType Directory -Path "$work/out"
        Copy-ReplayFile "$dest/$Case.bin" "$work/out/table.bin" $tables[$Case]
        if ($Case -eq 'large') { [IO.File]::WriteAllText("$work/out/results.tsv",'stale') }
    }
    $p = [AccordSample]::Run($work,"$dest/$Project/$Variant/app.exe",$Options,1)
    $text = [Text.Encoding]::UTF8.GetString($p.Output)
    if ($p.Exit -ne $Exit -or $text -cnotmatch "\A$Stdout\z" -or $p.Error -cne $Stderr) {
        throw "$work exit=$($p.Exit) stdout=[$text] stderr=[$($p.Error)]"
    }
    # 进程计时包括启动、输入和输出。两种渲染另保存宿主内部报告的时长。
    $render = if ($Case -in 'audio','ray' -and $Round -gt 0) {
        $m = [regex]::Match($text,'render_ms=(\d+\.\d{6})')
        if (!$m.Success) { throw "缺少渲染时间 $work" }
        [double]::Parse($m.Groups[1].Value, [Globalization.CultureInfo]::InvariantCulture)
    }
    if ($Project -eq 'mini-sql') { Confirm-ReplayFile "$work/out/table.bin" $tables[$Case] }
    $files = @(Get-ChildItem -LiteralPath $work -Force -File -Recurse)
    $count = [int]($Project -eq 'mini-sql') + [int][bool]$Product
    if ($files.Count -ne $count) { throw "缺失或多余文件 $work" }
    if ($Product) { Confirm-ReplayFile "$work/$Product" $expected[$Case] }
    [pscustomobject]@{
        project=$Project; variant=$Variant; case=$Case; round=$Round; exit=$p.Exit; stderr=$p.Error.TrimEnd()
        productSHA256=$expected[$Case]; ms=if ($Round -gt 0) { $p.Milliseconds }
        renderMs=$render
    }
}

$samples = foreach ($round in 0..$Rounds) {
    $order = if ($round % 2) { 'after','before' } else { 'before','after' }
    foreach ($variant in $order) {
        if ($round -eq 0) {
            Invoke-Replay mini-sql $variant edge 0 @('load','../read.sql') 0 'threads=1\n' '' 'out/results.tsv'
            Invoke-Replay mini-sql $variant large 0 @('load','../read.sql') 11 'threads=1\n' "OverflowSum`n" 'out/results.tsv'
            Invoke-Replay audio-dsp $variant badGain 0 @('513','NaN') 64 '' "usage: host [frames=1..96000 [gain=0..4]]`r`n" ''
            Invoke-Replay parallel-raytracer $variant badAngle 0 @('NaN') 2 '' '' ''
        }
        Invoke-Replay mini-sql $variant scan $round @('load','../scan.sql') 0 'threads=1\n' '' 'out/results.tsv'
        Invoke-Replay audio-dsp $variant audio $round @() 0 'frames=96000 gain=2 block=256 blocks=375 last=256 init_ms=\d+\.\d{6} render_ms=\d+\.\d{6} write_ms=\d+\.\d{6}\r\n' '' 'demo.wav'
        Invoke-Replay parallel-raytracer $variant ray $round @('37','soft','8','small') 0 'render_ms=\d+\.\d{6}\n' '' 'raytrace.bmp'
    }
}
$samples | Export-Csv -LiteralPath "$dest/samples.csv"
if ($Rounds) {
    $stats = foreach ($bucket in $samples | Where-Object round -GT 0 | Group-Object project,variant) {
        $group = $bucket.Group
        $ms = @($group.ms | Sort-Object)
        [pscustomobject]@{
            project=$group[0].project; variant=$group[0].variant; rounds=$Rounds
            medianMs=($ms[($Rounds - 1) -shr 1] + $ms[$Rounds -shr 1]) / 2
            minMs=$ms[0]; maxMs=$ms[-1]
        }
    }
    $stats | Export-Csv -LiteralPath "$dest/summary.csv"
    $stats | Format-Table -AutoSize
}
