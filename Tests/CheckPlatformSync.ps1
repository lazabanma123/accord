#requires -Version 7.4
# 在第五批 net-sync 临时副本中替换平台边界。保留协议、摘要、文件读取与写入。
param([Parameter(Mandatory)][string]$Project)
$ErrorActionPreference = 'Stop'
$projectRoot = (Resolve-Path -LiteralPath $Project).Path
$formal = (Resolve-Path -LiteralPath "$PSScriptRoot/..").Path
$dest = [IO.Directory]::CreateTempSubdirectory('accord-sync-').FullName
Write-Host "本次同步目录 $dest"
foreach ($name in 'data','scan','transfer','wire') {
    Copy-Item -LiteralPath "$projectRoot/src/$name.ac" -Destination "$dest/$name.ac"
}
function Read-Original([string]$name) {
    return [IO.File]::ReadAllText("$projectRoot/$name").Replace([Environment]::NewLine,"`n")
}
# 监听端和已连接流现在有不同的类型，端口查询已经检查监听是否成功。
$app = (Read-Original 'src/main.ac').Replace('    if ready listener == false { return Err ReadFailed; }','')
[IO.File]::WriteAllText("$dest/main.ac",$app)
[IO.File]::WriteAllText("$dest/socket.ac",@'
import std.platform.net;
pub opaque struct Link { raw: TcpStream }
pub fn listen_local = () -> TcpListener { net_listen () }
pub fn accept_local = sock: mut TcpListener -> Link { Link (net_accept sock 15000) }
pub fn connect_local = port: i32 -> Link { Link (net_connect port 10000) }
pub fn ready = sock: ref Link -> Bool { (net_status sock.raw) == 0 }
pub fn port_of = sock: ref TcpListener -> i32 { net_port sock }
pub fn send_byte = (sock: mut Link, byte: u8) -> i32 { net_write sock.raw byte }
pub fn flush = sock: mut Link -> i32 { net_flush sock.raw }
pub fn receive_byte = sock: mut Link -> i32 { net_read sock.raw 10000 }
pub fn finish = sock: mut Link -> i32 { net_finish sock.raw }
'@)
$walk = Read-Original 'src/walk.ac'
$walk = "import std.platform.dir;`nimport data;`npub fn make_dir = path: ref Vec u8 -> Result () IoError { dir.create path }`n" +
    $walk.Substring($walk.IndexOf('fn read_file ='))
$walk = $walk.Replace('search_path path','dir.open path')
$walk = $walk.Substring(0,$walk.IndexOf('        let kind = dir_next')) + @'
        let got = dir.next cursor |?;
        match got {
            None => { break; }
            Some child => {
                if vec.len entries >= 100000 { return Err InvalidArgument; }
                let name = path_join rel child.name |?;
'@ + "`n" + $walk.Substring($walk.IndexOf('        if valid name'))
$walk = $walk.Replace('if kind == 1','if child.directory == false').Replace('if kind == 2','if child.directory')
$walk = $walk.Insert($walk.LastIndexOf('    Ok ()'),"        }`n    }`n")
[IO.File]::WriteAllText("$dest/walk.ac",$walk)
$system = Read-Original 'system.inc'
$adapter = [IO.File]::ReadAllText("$formal/stdlib/hosts/windows.c") + "`n" +
    $system.Substring($system.IndexOf('int32_t accord_host_option_byte'))
[IO.File]::WriteAllText("$dest/adapted.c",$adapter)
$exe = "$dest/sync.exe"
& "$formal/.lake/build/bin/accord.exe" --allow Net --allow IO --allow Thread --host "$dest/adapted.c" --build $exe "$dest/main.ac"
if ($LASTEXITCODE) { throw '构建失败' }
$source = [IO.Directory]::CreateDirectory("$dest/源").FullName
$target = "$dest/目标"
$null = [IO.Directory]::CreateDirectory("$source/空 目录")
[IO.File]::WriteAllBytes("$source/中文 文件.bin",[byte[]]@(0,1,42,127,255))

function Start-SyncPeer([string[]]$arguments) {
    $info = [Diagnostics.ProcessStartInfo]::new($exe)
    $info.UseShellExecute = $false
    $info.CreateNoWindow = $true
    $info.RedirectStandardError = $info.RedirectStandardOutput = $true
    $info.Environment['ACCORD_PAR_THREADS'] = '1'
    $info.Environment['NET_SYNC_MODE'] = 'delta'
    foreach ($arg in $arguments) { $info.ArgumentList.Add($arg) }
    return [Diagnostics.Process]::Start($info)
}
foreach ($expected in 'files=1 bytes=5','files=0 bytes=0') {
    $server = Start-SyncPeer @('serve',$source)
    $client = $null
    try {
        $port = $server.StandardError.ReadLineAsync().WaitAsync([TimeSpan]::FromSeconds(10)).GetAwaiter().GetResult()
        if ($port -notmatch '^\d+$') { throw "服务未就绪 $port" }
        $client = Start-SyncPeer @('sync',$target,$port)
        foreach ($process in $client,$server) {
            if (!$process.WaitForExit(15000)) { throw '同步超时' }
            $out = $process.StandardOutput.ReadToEnd()
            if ($process.ExitCode -ne 0 -or !$out.Contains("$expected sync_ns=")) {
                throw "同步失败 $($process.ExitCode) $out $($process.StandardError.ReadToEnd())"
            }
        }
        if (![IO.Directory]::Exists("$target/空 目录") -or
            ([IO.File]::ReadAllBytes("$target/中文 文件.bin") -join ',') -ne '0,1,42,127,255') { throw '目标树不符' }
        Write-Host "net-sync $expected"
    } finally {
        foreach ($process in $client,$server) {
            if (!$process) { continue }
            if (!$process.HasExited) { $process.Kill($true); $null = $process.WaitForExit(5000) }
            $process.Dispose()
        }
    }
}
