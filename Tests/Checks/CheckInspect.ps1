#requires -Version 7.4
# 在仓库根目录先运行 lake build accord。
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$cli = Join-Path $PWD $(if ($IsWindows) { '.lake/build/bin/accord.exe' } else { '.lake/build/bin/accord' })

function Invoke-Accord([string[]]$arguments, [int]$code = 0, [string]$reason = '', [scriptblock]$session) {
    $info = [Diagnostics.ProcessStartInfo]::new($cli)
    $info.WorkingDirectory = $PWD.Path
    $info.UseShellExecute = $false
    $info.CreateNoWindow = $true
    $info.RedirectStandardInput = $info.RedirectStandardOutput = $info.RedirectStandardError = $true
    $info.StandardOutputEncoding = $info.StandardErrorEncoding = [Text.Encoding]::UTF8
    foreach ($arg in $arguments) { $info.ArgumentList.Add($arg) }
    $p = [Diagnostics.Process]::Start($info)
    try {
        $errors = $p.StandardError.ReadToEndAsync()
        if ($session) {
            & $session $p
            $p.StandardInput.WriteLine('quit')
        }
        $output = $p.StandardOutput.ReadToEndAsync()
        if (!$p.WaitForExit(15000)) { throw "进程未按时退出 $arguments" }
        $text = $output.Result.Trim()
        $err = $errors.Result.Trim()
        $stderrOK = if ($reason) { $err.Contains($reason) } else { !$err }
        if ($p.ExitCode -ne $code -or !$stderrOK -or (($session -or $reason) -and $text)) {
            throw "$arguments 预期 $code $reason，实际 $($p.ExitCode) $err $text"
        }
        if (!$session -and !$reason) { return $text }
    } finally {
        if (!$p.HasExited) { $p.Kill($true); $null = $p.WaitForExit(5000) }
        $p.Dispose()
    }
}

function Request-Inspection($process, [string]$command = 'build') {
    $process.StandardInput.WriteLine($command)
    $line = $process.StandardOutput.ReadLineAsync()
    if (!$line.Wait(15000) -or !$line.Result) { throw "未收到 $command 的响应" }
    return ConvertFrom-Json -InputObject $line.Result
}

function Assert-Inspection($report, [string]$caps, [bool]$alloc, [string]$trusted) {
    $s = $report.inspection
    if ($report.ok -isnot [bool] -or !$report.ok -or $report.warnings -isnot [array] -or
        $s.capabilities -isnot [array] -or ($s.capabilities -join ',') -cne $caps -or
        $s.alloc -isnot [bool] -or $s.alloc -ne $alloc -or
        $s.trusted -isnot [array] -or ($s.trusted -join ',') -cne $trusted -or
        $s.functions -isnot [array] -or 'main' -cnotin $s.functions.name) {
        throw "预期能力 [$caps]、堆分配 $alloc、外部符号 [$trusted]，实际 $($report | ConvertTo-Json -Depth 8)"
    }
}

function Assert-Moved($report) {
    if ($report.ok -isnot [bool] -or $report.ok -or $report.warnings -isnot [array] -or
        !$report.error.Contains(':5:5: MOVED:') -or $report.PSObject.Properties['inspection']) {
        throw "应保留移交错误且不附带过期摘要 $($report | ConvertTo-Json -Depth 8)"
    }
}

$heap = Invoke-Accord @('--inspect','examples/move.ac') | ConvertFrom-Json
Assert-Inspection $heap '' $true ''
if ((Invoke-Accord @('--check','examples/move.ac')) -cne 'OK') { throw '普通堆不需要授权' }
$warn = Invoke-Accord @('--inspect','examples/self-move.ac') | ConvertFrom-Json
Assert-Inspection $warn '' $true ''
if ($warn.warnings.Count -ne 2 -or !$warn.warnings[0].Contains('SELF_MOVE:') -or
    !$warn.warnings[1].Contains('SELF_ASSIGN:')) { throw '缺少同名移交或自赋值警告' }

# play 仅通过自动清理调用 handoff，检查时仍需 Audio。
$release = 'examples/release.ac'
Assert-Inspection (Invoke-Accord @('--inspect',$release) | ConvertFrom-Json) 'Audio' $true 'handoff'
Invoke-Accord @('--check',$release) 1 'CAPABILITY: 未授权 Audio'
if ((Invoke-Accord @('--allow','Audio','--check',$release)) -cne 'OK') { throw 'Audio 授权未生效' }

$invalid = 'examples/invalid/ffi-moved.ac'
Assert-Moved (Invoke-Accord @('--inspect',$invalid) 1 | ConvertFrom-Json)

# 外部声明显式要求 Alloc。未被入口调用的函数也引用了外部符号。
$source = @'
extern "C" fn custom: () -> i32 with Alloc mock const 1;
extern "C" fn unused: () -> i32 with Unused mock const 2;
fn dormant = () -> i32 { unused () }
fn ask = () -> i32 { custom () }
fn main = () -> i32 { ask () }
'@
$dir = [IO.Directory]::CreateTempSubdirectory('accord-inspect-')
$file = Join-Path $dir.FullName 'main.ac'
try {
    [IO.File]::WriteAllText($file, $source)
    $ffi = Invoke-Accord @('--inspect',$file) | ConvertFrom-Json
    Assert-Inspection $ffi 'Alloc' $false 'custom'
    $main = $ffi.inspection.functions | Where-Object name -CEQ 'main'
    $ask = $ffi.inspection.functions | Where-Object name -CEQ 'ask'
    $custom = $ffi.inspection.functions | Where-Object name -CEQ 'custom'
    if ('ask' -cnotin $main.calls -or $main.directCapabilities.Count -or $ask.directAlloc -or
        'custom' -cnotin $ask.calls -or $ask.directCapabilities.Count -or
        'Alloc' -cnotin $custom.directCapabilities -or $custom.sources.Alloc -cne 'custom' -or
        $ask.line -ne 4 -or $ask.column -ne 4) {
        throw '应通过 main → ask → custom 找到显式 Alloc，且保留 ask 的定义位置'
    }
    Invoke-Accord @('--check',$file) 1 'CAPABILITY: 未授权 Alloc'
    $dest = Join-Path $dir.FullName 'denied.exe'
    Invoke-Accord @('--build',$dest,$file) 1 'CAPABILITY: 未授权 Alloc'
    if ([IO.File]::Exists($dest)) { throw '未授权的构建不应产生文件' }
    Invoke-Accord @('--allow','Alloc','--inspect',$file) 2 '用法'
    if ((Invoke-Accord @('--allow','Alloc','--check',$file)) -cne 'OK') { throw 'Alloc 授权未生效' }

    Invoke-Accord @('--incremental','--inspect',$file) -session {
        param($child)
        $first = Request-Inspection $child
        $again = Request-Inspection $child
        Assert-Inspection $first 'Alloc' $false 'custom'
        Assert-Inspection $again 'Alloc' $false 'custom'
        if ($first.hit -or !$again.hit -or $again.parsedFiles -or $again.loweredFunctions) {
            throw '相同文件的第二次检查没有复用结果'
        }
        Copy-Item -LiteralPath $invalid -Destination $file
        Assert-Moved (Request-Inspection $child)
        [IO.File]::WriteAllText($file, $source)
        $restored = Request-Inspection $child
        Assert-Inspection $restored 'Alloc' $false 'custom'
        if (!$restored.hit) { throw '失败后没有保留上一次成功结果' }
        if (!(Request-Inspection $child 'reset').ok) { throw 'reset 失败' }
        $fresh = Request-Inspection $child
        Assert-Inspection $fresh 'Alloc' $false 'custom'
        if ($fresh.hit -or !$fresh.parsedFiles) { throw 'reset 后仍复用旧结果' }
    }
} finally {
    [IO.File]::Delete((Join-Path $dir.FullName 'denied.exe'))
    [IO.File]::Delete($file)
    $dir.Delete()
}
Write-Host '检查通过，覆盖入口能力、自动清理、显式 Alloc、警告、MOVED 和增量恢复。'
