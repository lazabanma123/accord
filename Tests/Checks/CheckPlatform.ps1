#requires -Version 7.4
# 在 x64 Developer PowerShell 中先运行 lake build accord。
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
if (!$IsWindows) { throw '此适配器只支持 Windows x64' }
$cli = Join-Path $PSScriptRoot '../../.lake/build/bin/accord.exe'
$fixtures = Join-Path $PSScriptRoot '../../Tests/fixtures'
$adapter = Join-Path $PSScriptRoot '../../stdlib/hosts/windows.c'
$work = [IO.Directory]::CreateTempSubdirectory('accord-platform-').FullName
$grants = @('--allow','IO','--allow','Net')
$network = "$fixtures/platform-net.ac"
$directory = "$fixtures/platform-dir.ac"
Write-Host "本次测试目录 $work"

function Start-PlatformProcess([string]$file, [string[]]$arguments) {
    $info = [Diagnostics.ProcessStartInfo]::new($file)
    $info.CreateNoWindow = $true
    $info.UseShellExecute = $false
    $info.RedirectStandardOutput = $true
    $info.RedirectStandardError = $true
    $info.StandardOutputEncoding = [Text.Encoding]::UTF8
    $info.StandardErrorEncoding = [Text.Encoding]::UTF8
    foreach ($arg in $arguments) { $info.ArgumentList.Add($arg) }
    return [Diagnostics.Process]::Start($info)
}

function Stop-PlatformProcess($p) {
    if (!$p.HasExited) {
        $p.Kill($true)
        if (!$p.WaitForExit(5000)) { throw "进程未退出 $($p.Id)" }
    }
    $p.Dispose()
}

function Invoke-PlatformCheck([string]$file, [string[]]$arguments, [int]$code = 0, [string]$errorText = '') {
    $p = Start-PlatformProcess $file $arguments
    try {
        $output = $p.StandardOutput.ReadToEndAsync()
        $errors = $p.StandardError.ReadToEndAsync()
        if (!$p.WaitForExit(30000)) { throw "超时 $file $arguments" }
        $text = $errors.Result.Trim()
        $different = if ($code -eq 1) { !$text.Contains($errorText) } else { $text -cne $errorText }
        if ($p.ExitCode -ne $code -or $different -or
            (!$errorText -and $text) -or ($code -ne 0 -and $output.Result)) {
            throw "$file $arguments 预期 $code $errorText，实际 $($p.ExitCode) $text $($output.Result)"
        }
        return $output.Result
    } finally { Stop-PlatformProcess $p }
}

# 未授权必须在尝试打开宿主之前失败。普通导入、显式授权和真实 C 绑定分别核对。
$null = Invoke-PlatformCheck $cli @('--allow','IO','--host',"$work/missing.c",'--emit-c',$network) 1 'CAPABILITY: 未授权 Net'
$null = Invoke-PlatformCheck $cli @('--allow','Net','--check',$directory) 1 'CAPABILITY: 未授权 IO'
$null = Invoke-PlatformCheck $cli ($grants + @('--emit-c',$network)) 1 '需要 --host'
$null = Invoke-PlatformCheck $cli ($grants + @($network)) 1 'UNBOUND_FFI:'
$bad = @{
    'MOVED:' = 'import std.platform.dir; fn main = () -> i32 { let a = dir_cursor(); let b = a; dir_advance(a) }'
    'ACCESS:' = 'import std.platform.net; fn read = s: ref TcpStream -> i32 { net_read(s, 0) } fn main = () -> i32 { let c = net_connect(0, 0); read(c) }'
    'TYPE: 需要 TcpStream' = 'import std.platform.net; fn main = () -> i32 { let a = net_listen(); net_read(a, 0) }'
    'FFI: release' = 'import std.platform.net; fn main = () -> i32 { let a = net_listen(); net_stop(a); 0 }'
}
foreach ($reason in $bad.Keys) {
    [IO.File]::WriteAllText("$work/reject.ac", $bad[$reason])
    $null = Invoke-PlatformCheck $cli ($grants + @('--check',"$work/reject.ac")) 1 $reason
}
$audit = Invoke-PlatformCheck $cli ($grants + @('--trust',$network)) | ConvertFrom-Json
foreach ($name in 'net_stop','net_close','net_udp_close') {
    if ($name -notin $audit.trusted) { throw "--trust 漏报 $name" }
}
Write-Host '授权、绑定、句柄类型和自动释放检查通过'

function Read-PlatformPort($p) {
    $line = $p.StandardError.ReadLineAsync().WaitAsync([TimeSpan]::FromSeconds(7)).GetAwaiter().GetResult()
    if ($line -notmatch '^\d+$' -or [int]$line -lt 1 -or [int]$line -gt 65535) {
        throw "本次程序未给出有效端口 $line"
    }
    return [int]$line
}

function Test-PlatformEcho([string]$exe, [string]$counts) {
    $p = Start-PlatformProcess $exe @()
    $tcp = [Net.Sockets.TcpClient]::new()
    $udp = [Net.Sockets.UdpClient]::new()
    try {
        $tcpPort = Read-PlatformPort $p
        $udpPort = Read-PlatformPort $p
        $ip = [Net.IPAddress]::Loopback
        $tcp.ReceiveTimeout = $tcp.SendTimeout = $udp.Client.ReceiveTimeout = $udp.Client.SendTimeout = 5000
        $null = $tcp.ConnectAsync($ip,$tcpPort).WaitAsync([TimeSpan]::FromSeconds(5)).GetAwaiter().GetResult()
        $udp.Connect($ip,$udpPort)
        if ($udp.Send([byte[]]@(63),1) -ne 1) { throw 'UDP 请求未发出' }
        $remote = [Net.IPEndPoint]::new($ip,0)
        $reply = $udp.Receive([ref]$remote)
        if ($remote.Port -ne $udpPort -or ($reply -join ',') -ne '0,255') { throw 'UDP 回复不符' }
        if ($udp.Send([byte[]]@(),0) -ne 0) { throw 'UDP 空数据报发送失败' }

        $payload = [byte[]]::new(65536)
        [Random]::new(63).NextBytes($payload)
        $stream = $tcp.GetStream()
        $stream.Write($payload,0,3)
        $stream.Write($payload,3,$payload.Length - 3)
        $tcp.Client.Shutdown([Net.Sockets.SocketShutdown]::Send)
        $echo = [byte[]]::new($payload.Length)
        $stream.ReadExactly($echo,0,$echo.Length)
        if (![Linq.Enumerable]::SequenceEqual[byte]($payload,$echo) -or $stream.ReadByte() -ne -1) {
            throw 'TCP 回显内容或 EOF 不符'
        }
        if (!$p.WaitForExit(5000)) { throw '网络程序未退出' }
        $errors = $p.StandardError.ReadToEnd().Trim()
        if ($p.ExitCode -ne 0 -or $errors -cne $counts -or $p.StandardOutput.ReadToEnd()) {
            throw "网络程序退出 $($p.ExitCode) $errors"
        }
        Write-Host "TCP 65536 字节、UDP 心跳和 EOF 通过 $errors"
    } finally {
        $tcp.Dispose()
        $udp.Dispose()
        Stop-PlatformProcess $p
    }
}

# 先运行原版，再用独立计数版核对实际系统调用。计数仅包住适配器。
$meter = "$work/meter.c"
[IO.File]::WriteAllText($meter, [IO.File]::ReadAllText("$fixtures/platform-audit.h") + [Environment]::NewLine +
    [IO.File]::ReadAllText($adapter))
foreach ($variant in 'plain','counted') {
    $source = if ($variant -eq 'plain') { $adapter } else { $meter }
    $netCounts = if ($variant -eq 'plain') { '' } else { 'heap=6/6 wsa=6/6 sockets=6/6 search=0/0' }
    $exe = "$work/$variant.exe"
    $null = Invoke-PlatformCheck $cli ($grants + @('--host',$source,'--build',$exe,$network))
    Test-PlatformEcho $exe $netCounts
}

$root = [IO.Directory]::CreateDirectory("$work/源 目录").FullName
$child = "$root/空 子目录"
[IO.File]::WriteAllText("$root/a.txt",'content')
[IO.File]::WriteAllBytes("$root/中文 空文件",[byte[]]@())
$long = '树' * 64
[IO.File]::WriteAllBytes("$root/$long",[byte[]]@())
$expected = @('Fa.txt','F中文 空文件','D空 子目录',"F$long") | Sort-Object -CaseSensitive
$dir = "$work/directory.exe"
$null = Invoke-PlatformCheck $cli @('--allow','IO','--host',$adapter,'--build',$dir,$directory)
foreach ($round in 1..2) {
    $output = Invoke-PlatformCheck $dir @($root,$child)
    $items = $output.TrimEnd().Split([char]10) | Sort-Object -CaseSensitive
    if (($items -join '|') -cne ($expected -join '|')) {
        throw "第 $round 次枚举不符 $output"
    }
}
if (Invoke-PlatformCheck $dir @($child)) { throw '空目录不应有条目' }
$null = Invoke-PlatformCheck $dir @("$root/missing") 2
$null = Invoke-PlatformCheck $dir @("$root/a.txt") 2
$null = Invoke-PlatformCheck $dir @($root,"$root/a.txt") 2
$null = Invoke-PlatformCheck $dir @("$root/*") 2
if ([IO.File]::ReadAllText("$root/a.txt") -cne 'content') { throw '不应改写同名文件' }
$links = [IO.Directory]::CreateDirectory("$work/links").FullName
$junction = New-Item -ItemType Junction -Path "$links/alias" -Target $child
$null = Invoke-PlatformCheck $dir @($junction.FullName) 2
$null = Invoke-PlatformCheck $dir @($links) 2
$measuredDir = "$work/measured-dir.exe"
$null = Invoke-PlatformCheck $cli @('--allow','IO','--host',$meter,'--build',$measuredDir,$directory)
$dirCounts = 'heap=1/1 wsa=0/0 sockets=0/0 search=1/1'
$null = Invoke-PlatformCheck $measuredDir @($root) 0 $dirCounts
$null = Invoke-PlatformCheck $measuredDir @($links) 2 $dirCounts
Write-Host "正常枚举及拒绝重解析点通过 $dirCounts"

$edges = "$work/edges.exe"
$null = Invoke-PlatformCheck $cli ($grants + @('--host',$meter,'--build',$edges,"$fixtures/platform-edges.ac"))
$counts = 'heap=5/5 wsa=3/3 sockets=3/3 search=1/1'
$null = Invoke-PlatformCheck $edges @($root) 2 $counts
Write-Host "嵌入 NUL 导致提前退出，已核对清理 $counts"
