#requires -Version 7.4
# 在 Windows x64 Developer PowerShell 中先运行 lake build accord。
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
if (!$IsWindows) { throw '需要 Windows x64 适配器' }
$cli = Join-Path $PSScriptRoot '../../.lake/build/bin/accord.exe'
$adapter = Join-Path $PSScriptRoot '../../stdlib/hosts/windows.c'
$fs = Join-Path $PSScriptRoot '../fixtures/platform87-fs.ac'
$net = Join-Path $PSScriptRoot '../fixtures/platform87-net.ac'
$clock = Join-Path $PSScriptRoot '../fixtures/platform87-time.ac'

function Invoke-Platform87([string]$file, [string[]]$arguments, [int]$code = 0, [string]$reason = '') {
    $info = [Diagnostics.ProcessStartInfo]::new($file)
    $info.CreateNoWindow = $true
    $info.UseShellExecute = $false
    $info.RedirectStandardOutput = $true
    $info.RedirectStandardError = $true
    $info.StandardOutputEncoding = $info.StandardErrorEncoding = [Text.Encoding]::UTF8
    foreach ($arg in $arguments) { $info.ArgumentList.Add($arg) }
    $p = [Diagnostics.Process]::Start($info)
    try {
        $output = $p.StandardOutput.ReadToEndAsync()
        $errors = $p.StandardError.ReadToEndAsync()
        if (!$p.WaitForExit(30000)) {
            $p.Kill($true)
            if (!$p.WaitForExit(5000)) { throw "进程无法停止 $file" }
            throw "运行超时 $file $arguments"
        }
        $text = $errors.Result.Trim()
        $stderrOK = if ($reason) { $text.Contains($reason) } else { !$text }
        if ($p.ExitCode -ne $code -or !$stderrOK -or ($code -ne 0 -and $output.Result)) {
            throw "$file $arguments 预期 $code $reason，实际 $($p.ExitCode) $text $($output.Result)"
        }
        return $output.Result
    } finally { $p.Dispose() }
}

$null = Invoke-Platform87 $cli @('--check',$fs) 1 'CAPABILITY: 未授权 IO'
$null = Invoke-Platform87 $cli @('--check',$net) 1 'CAPABILITY: 未授权 Net'
$null = Invoke-Platform87 $cli @('--allow','IO','--check',$clock) 1 'CAPABILITY: 未授权 Time'
$grants = @('--allow','IO','--allow','Time')
$null = Invoke-Platform87 $cli ($grants + @('--emit-c',$clock)) 1 '需要 --host'
$null = Invoke-Platform87 $cli ($grants + @($clock)) 1 'UNBOUND_FFI: time_monotonic_ms'
$trust = Invoke-Platform87 $cli ($grants + @('--trust',$clock)) | ConvertFrom-Json
if ('time_monotonic_ms' -notin $trust.trusted -or 'Time' -notin $trust.capabilities) {
    throw '时钟或能力未列入 --trust'
}

$work = [IO.Directory]::CreateTempSubdirectory('accord-platform87-')
try {
    $dir = $work.FullName
    $reader = "$dir/fs.exe"
    $sender = "$dir/net.exe"
    $timer = "$dir/time.exe"
    $null = Invoke-Platform87 $cli @('--allow','IO','--host',$adapter,'--build',$reader,$fs)
    $null = Invoke-Platform87 $cli @('--allow','Net','--host',$adapter,'--build',$sender,$net)
    $null = Invoke-Platform87 $cli ($grants + @('--host',$adapter,'--build',$timer,$clock))

    $root = [IO.Directory]::CreateDirectory("$dir/文件 集").FullName
    $empty = [IO.Directory]::CreateDirectory("$root/空目录").FullName
    $source = "$root/in.bin"
    $target = "$root/中文 副本"
    $bytes = [byte[]]::new(4123)
    [Random]::new(87).NextBytes($bytes)
    [IO.File]::WriteAllBytes($source,$bytes)
    $null = Invoke-Platform87 $reader @($source,$target)
    if (![Linq.Enumerable]::SequenceEqual[byte]($bytes,[IO.File]::ReadAllBytes($target))) {
        throw '二进制文件复制结果有差异'
    }
    $null = Invoke-Platform87 $reader @("$root/missing",$target) 2
    if (![Linq.Enumerable]::SequenceEqual[byte]($bytes,[IO.File]::ReadAllBytes($target))) {
        throw '源文件缺失时不应改动目标'
    }
    [IO.File]::WriteAllBytes($source,[byte[]]@())
    $null = Invoke-Platform87 $reader @($source,$target)
    if ([IO.File]::ReadAllBytes($target).Length -ne 0) { throw '空文件未截断旧目标' }
    $null = Invoke-Platform87 $reader @($source,$empty) 2
    $null = Invoke-Platform87 $reader @($target) 2
    if (Invoke-Platform87 $reader @($empty)) { throw '空目录出现条目' }

    # 条目数超过初始容量，检查扩容后名称和目录标志仍跟随各自的条目。
    $expected = @('D空目录','Fin.bin','F中文 副本')
    foreach ($i in 1..9) {
        [IO.File]::WriteAllText("$root/file$i",'x')
        $expected += "Ffile$i"
    }
    $actual = (Invoke-Platform87 $reader @($root)).TrimEnd().Split([char]10)
    if (Compare-Object $expected $actual -CaseSensitive) { throw "目录条目不符 $actual" }
    Write-Host '文件读写、截断、错误路径和目录结果通过'

    # 未导入 std.platform.process，程序结果由默认入口打印，不能只看退出码。
    $result = (Invoke-Platform87 $sender @()).Trim()
    if ($result -cne '0') { throw "TCP 发送检查失败 $result" }
    Write-Host 'TCP 回环的区间、冲刷、跨块、EOF 和写端关闭通过'

    # 用进程外同一 Windows 计数器的两次采样包住子进程，允许连续读数相同。
    Add-Type -TypeDefinition @"
using System.Runtime.InteropServices;
public static class AccordPlatform87Clock {
    [DllImport("kernel32.dll")] public static extern ulong GetTickCount64();
}
"@
    $before = [AccordPlatform87Clock]::GetTickCount64()
    $value = Invoke-Platform87 $timer @()
    $after = [AccordPlatform87Clock]::GetTickCount64()
    if ($value -notmatch '^[0-9]+$' -or [uint64]$value -lt $before -or [uint64]$value -gt $after) {
        throw "时钟读数 $value 超出 $before..$after 毫秒"
    }
    # 固定超过 32 位的值，防止机器刚启动时错误截断被掩盖。
    $wide = "$dir/wide.c"
    [IO.File]::WriteAllText($wide,'uint64_t accord_host_time_monotonic_ms(void) { return UINT64_C(4294967301); }')
    $value = Invoke-Platform87 $cli ($grants + @('--host',$wide,'--native',$clock))
    if ($value -cne '4294967301') { throw "u64 时钟读数截断 $value" }
    Write-Host 'Time 授权、宿主绑定、单调毫秒读数和 u64 传递通过'
} finally {
    if ($work.Parent.FullName -eq [IO.Path]::TrimEndingDirectorySeparator([IO.Path]::GetTempPath()) -and
        $work.Name.StartsWith('accord-platform87-')) {
        $work.Delete($true)
    }
}
