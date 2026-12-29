#requires -Version 7.2
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false # 五槽运行故意失败
Push-Location "$PSScriptRoot/../.."
try {
    if ($IsWindows -and (!$env:INCLUDE -or !$env:LIB)) {
        $finder = "${env:ProgramFiles(x86)}/Microsoft Visual Studio/Installer/vswhere.exe"
        $vs = & $finder -latest -products '*' -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath
        if (!$vs) { throw '需要 VS C++ 工具和 Windows SDK' }
        & "$vs/Common7/Tools/Launch-VsDevShell.ps1" -Arch amd64 -HostArch amd64 -SkipAutomaticLocation | Out-Null
    }

    $ac = './.lake/build/bin/accord'
    $dir = '.lake/one-plus-one'
    $src = "$dir/program.ac"
    javac -d $dir "$PSScriptRoot/OnePlusOne.java"
    if ($LASTEXITCODE) { throw 'javac failed' }
    $jvm = java -cp $dir OnePlusOne $src
    if ($LASTEXITCODE -or $jvm -ne '2') { throw 'JVM failed' }
    Get-Content $src
    "JVM                   1 + 1 = $jvm"

    $answer = & $ac --trace $src 2> "$dir/trace.txt"
    if ($LASTEXITCODE -or $answer -ne $jvm) { throw 'Trace failed' }
    $events = Get-Content "$dir/trace.txt"
    if (($events -eq 'Call gc_new').Count -ne 3 -or $events -notcontains 'Call #impl[Add,Gc].add' -or
        $events -notcontains 'Call gc_collect' -or $events -notcontains 'F heap') { throw 'Missing GC events' }

    $six = & $ac --heap-limit 6 $src
    if ($LASTEXITCODE -or $six -ne $jvm) { throw 'Six slots failed' }
    "Accord (6 slots)      1 + 1 = $six"
    $five = & $ac --heap-limit 5 $src 2> "$dir/oom.txt"
    if ($LASTEXITCODE -ne 1 -or $five -or !(Select-String -Quiet -SimpleMatch 'OOM:' "$dir/oom.txt")) {
        throw 'Expected OOM with five slots'
    }
    'Accord (5 slots)      1 + 1 = OutOfMemory'
    $native = & $ac --native $src
    if ($LASTEXITCODE -or $native -ne $jvm) { throw 'C11 failed' }
    "Accord (C11 + Clang)  1 + 1 = $native"
} finally {
    Pop-Location
}
