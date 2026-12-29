#requires -Version 7.4
# 在仓库根目录运行。只接受 inputs.csv 标记的可信 G4 源码。
param(
    [Parameter(Mandatory)][string]$OutDir,
    [string]$Projects = '../accord-project',
    [string]$Cli = '.lake/build/bin/accord.exe',
    [ValidateRange(0,50)][int]$Rounds = 0
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
if (!$IsWindows -or [Runtime.InteropServices.RuntimeInformation]::ProcessArchitecture -ne 'X64' -or
    !$env:INCLUDE -or !$env:LIB) { throw '需要 Windows x64 Developer PowerShell' }
$lean = & lean --print-prefix
if ($LASTEXITCODE -or !$lean) { throw '未找到项目工具链' }
$flags = @('-std=c11','-pedantic-errors','-Wall','-Wextra','-Werror','-O2',
    '--target=x86_64-pc-windows-msvc','-isystem',"$lean/include/clang")
Add-Type -Path ./bench/Sample.cs
$compiler = (Resolve-Path -LiteralPath $Cli).Path
$cliHash = (Get-FileHash -LiteralPath $compiler).Hash
$dest = (New-Item -ItemType Directory -Path $OutDir).FullName
$inputs = Import-Csv -LiteralPath "$PSScriptRoot/inputs.csv"
$modules = [ordered]@{'mini-http'='text.ac'; 'audio-dsp'='precision.ac'}
$utf8 = [Text.UTF8Encoding]::new($false,$true)

# 两边使用同一批括号调用源码。先验证摘要，再迁移旧导入和替换辅助模块。
function Copy-ProjectSources($Project, $Variant, $Dir) {
    $null = New-Item -ItemType Directory -Path "$Dir/src"
    foreach ($item in $inputs) {
        $batch,$name,$path = $item.path.Split('/',3)
        if ($name -ne $Project) { continue }
        $target = "$Dir/$path"
        Copy-Item -LiteralPath "$Projects/$batch/$name/$path" -Destination $target
        $hash = (Get-FileHash -LiteralPath $target).Hash
        if ($hash -cne $item.callsSha256) {
            if ($hash -ceq $item.sha256) {
                throw "旧版调用语法，请将 -Projects 指向括号调用副本。见 bench/stdlib/README.md ($($item.path))"
            }
            throw "G4 输入与基线不符 $($item.path)"
        }
        if (!$path.EndsWith('.ac')) { continue }
        $s = [IO.File]::ReadAllText($target,$utf8).Replace('import std.vec;','import std.collections.vec;')
        $s = $s.Replace('import std.bytes;','import std.platform.bytes;')
        if ($Variant -eq 'after') {
            if ($path -eq "src/$($modules[$Project])") {
                $s = [IO.File]::ReadAllText("$PSScriptRoot/$($modules[$Project])",$utf8)
            }
            if ($path -eq 'src/protocol.ac') { $s = $s -creplace '\bText\b','Str' }
        }
        [IO.File]::WriteAllText($target,$s.Replace("`r`n","`n"),$utf8)
    }
    if ($Project -eq 'mini-http') {
        Copy-Item -LiteralPath "$PSScriptRoot/http.ac" -Destination "$Dir/src/http.ac"
    }
}

function Write-GeneratedFile([string[]]$Options, $File) {
    $p = [AccordSample]::Run($dest,$compiler,$Options,0)
    if ($p.Exit -or $p.Error -or !$p.Output.Length) {
        throw "生成 $File 失败 $($p.Exit) $($p.Error) $($utf8.GetString($p.Output))"
    }
    [IO.File]::WriteAllBytes($File,$p.Output)
}

function Build-App($Project, $Variant) {
    $dir = (New-Item -ItemType Directory -Path "$dest/$Project/$Variant").FullName
    Copy-ProjectSources $Project $Variant $dir
    $objs = @("$dir/main.obj")
    if ($Project -eq 'audio-dsp') {
        Write-GeneratedFile @('--emit-header',"$dir/src/dsp.ac") "$dir/dsp.h"
        Write-GeneratedFile @('--emit-lib',"$dir/src/dsp.ac") "$dir/main.c"
        & "$lean/bin/clang.exe" @flags -I $dir -c "$dir/host.c" -o "$dir/host.obj"
        if ($LASTEXITCODE) { throw "编译离线客户端失败 $dir" }
        $objs += "$dir/host.obj"
    } else {
        Write-GeneratedFile @('--allow','IO','--emit-c',"$dir/src/http.ac") "$dir/main.c"
    }
    & "$lean/bin/clang.exe" @flags -c "$dir/main.c" -o "$dir/main.obj"
    if ($LASTEXITCODE) { throw "编译失败 $dir" }
    & "$lean/bin/lld.exe" -flavor link /nologo /defaultlib:libcmt /defaultlib:oldnames "/out:$dir/app.exe" @objs
    if ($LASTEXITCODE) { throw "链接失败 $dir" }
    if ((Get-FileHash -LiteralPath $compiler).Hash -cne $cliHash) { throw '构建期间 CLI 已改变' }

    $helper = "$dir/src/$($modules[$Project])"
    $code = @(Get-Content -LiteralPath $helper -Encoding utf8 | Where-Object {$_ -notmatch '^\s*(//|$)'})
    $all = @(Get-ChildItem -LiteralPath "$dir/src" -Filter '*.ac' |
        Where-Object Name -NE 'http.ac' | Get-Content -Encoding utf8 | Where-Object {$_ -notmatch '^\s*(//|$)'})
    [pscustomobject]@{
        project=$Project; variant=$Variant; helperLines=$code.Length; projectLines=$all.Length
        hexTokens=[regex]::Matches(($code -join "`n"),'\b0x[0-9a-fA-F]+\b').Count
        helperSHA256=(Get-FileHash -LiteralPath $helper).Hash; cliSHA256=$cliHash
        cSHA256=(Get-FileHash -LiteralPath "$dir/main.c").Hash; exeSHA256=(Get-FileHash -LiteralPath "$dir/app.exe").Hash
    }
}

$builds = foreach ($project in $modules.Keys) {
    foreach ($variant in 'before','after') { Build-App $project $variant }
}
$builds | Export-Csv -LiteralPath "$dest/builds.csv"
$builds | Format-Table project,variant,helperLines,projectLines,hexTokens

$head = "GET /health HTTP/1.1`r`nHoSt: local`r`nX-Key: 42`r`n`r`n"
$reply = "HTTP/1.1 200 OK`r`nContent-Type: application/json`r`nContent-Length: 50`r`nConnection: close`r`n`r`n" +
    '{"requests":1024,"uptime_ms":18446744073709551615}'
$wave = 'BA6DF99F1AC1411025023A95F0AFB7207E3D5F37AF827641BDA1DAE176380E44'

function Invoke-Case($Project, $Variant, $Case, $Round, [string[]]$Options, $Status, $Output, $ErrorText) {
    $dir = (New-Item -ItemType Directory -Path "$dest/$Case-$Variant-$Round").FullName
    $p = [AccordSample]::Run($dir,"$dest/$Project/$Variant/app.exe",$Options,1)
    $text = $utf8.GetString($p.Output)
    $render = $null
    if ($Case -eq 'audio') {
        $pattern = '\Aframes=96000 gain=2 block=256 blocks=375 last=256 init_ms=\d+\.\d{6} render_ms=(\d+\.\d{6}) write_ms=\d+\.\d{6}\r\n\z'
        $match = [regex]::Match($text,$pattern)
        if (!$match.Success) { throw "音频报告不符 $dir $text" }
        $render = [double]::Parse($match.Groups[1].Value,[Globalization.CultureInfo]::InvariantCulture)
        $digest = (Get-FileHash -LiteralPath "$dir/demo.wav").Hash
        if ($digest -cne $wave) { throw "WAV 与 G4 基线不符 $dir" }
    } else {
        if (!$text.Equals($Output,[StringComparison]::Ordinal)) { throw "输出不符 $dir [$text]" }
        $digest = [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($p.Output))
    }
    if ($p.Exit -ne $Status -or $p.Error -cne $ErrorText -or
        @(Get-ChildItem -LiteralPath $dir -Force).Count -ne [int]($Case -eq 'audio')) {
        throw "失败 $dir exit=$($p.Exit) stderr=[$($p.Error)]"
    }
    [pscustomobject]@{
        project=$Project; variant=$Variant; case=$Case; round=$Round; exit=$p.Exit; outputSHA256=$digest
        ms=if ($Round) { $p.Milliseconds }
        renderMs=if ($Round) { $render }
    }
}

$samples = foreach ($round in 0..$Rounds) {
    $order = if ($round % 2) { 'after','before' } else { 'before','after' }
    foreach ($variant in $order) {
        if (!$round) {
            foreach ($n in 65536,65537) {
                $req = "POST /echo HTTP/1.1`r`nHost: local`r`nContent-Length: $n`r`n`r`n"
                $status = if ($n -eq 65536) { 2 } else { 4 }
                Invoke-Case mini-http $variant "echo$n" 0 @($req) $status '' ''
            }
            Invoke-Case audio-dsp $variant badGain 0 @('513','NaN') 64 '' "usage: host [frames=1..96000 [gain=0..4]]`r`n"
        }
        Invoke-Case mini-http $variant health $round @($head) 0 $reply ''
        Invoke-Case audio-dsp $variant audio $round @() 0 '' ''
    }
}
$samples | Export-Csv -LiteralPath "$dest/samples.csv"

function Get-Median($Values) {
    $sorted = @($Values | Sort-Object)
    ($sorted[($sorted.Length-1) -shr 1] + $sorted[$sorted.Length -shr 1]) / 2
}
if ($Rounds) {
    $stats = foreach ($group in $samples | Where-Object round -GT 0 | Group-Object project,variant) {
        $runs = $group.Group
        [pscustomobject]@{
            project=$runs[0].project; variant=$runs[0].variant; rounds=$runs.Count
            medianMs=Get-Median $runs.ms
            medianRenderMs=if ($runs[0].case -eq 'audio') { Get-Median $runs.renderMs }
        }
    }
    $stats | Export-Csv -LiteralPath "$dest/summary.csv"
    $stats | Format-Table -AutoSize
}
