#requires -Version 7.4
# 从包含 SQL 的 bench/Run.ps1 输出复用普通可执行文件。只运行可信的本机基准。
param(
    [Parameter(Mandatory)][string]$RunDir,
    [Parameter(Mandatory)][string]$OutDir,
    [ValidateRange(1,31)][int]$Rounds = 3
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$inputDir = (Resolve-Path -LiteralPath "$RunDir/sql").Path
$dest = (New-Item -ItemType Directory -Path $OutDir).FullName
$bench = (Resolve-Path "$PSScriptRoot/Sample.cs").Path
Add-Type -Path $bench
$exe = "$inputDir/plain.exe"
$hash = (Get-FileHash -LiteralPath $exe).Hash
$tableHash = '0C7ADED550C3A6FE3AF8E837B208B00CE7121761325B99D146BA7020E78E5F47'
$source = "$inputDir/scan.sql"
$oracle = "$inputDir/sql-1-1/out/results.tsv"
function Confirm-SqlInput([string]$Path, [string]$Digest) {
    if ((Get-FileHash -LiteralPath $Path).Hash -ne $Digest) { throw "输入不符合基线 $Path" }
}
Confirm-SqlInput $source 'ECC5524CFD85FF4E879BA41D1F3D32EC6FAB9145F49607812300BE1B3B1C90FC'
Confirm-SqlInput $oracle '174B31CC6C5D1DB756D160267C27727E2CBAD074019F89D602A878704601449F'
Confirm-SqlInput "$inputDir/table.bin" $tableHash
$sql = [IO.File]::ReadAllText($source)
$tsv = [IO.File]::ReadAllText($oracle)
$cases = @(
    @{name='empty'; sql="`n"; result=''}
    @{name='index'; sql="SELECT COUNT(*) FROM t WHERE id = 50003;`n"; result="1`n`n"}
    @{name='one'; sql=$sql.Substring(0,$sql.IndexOf("`n")+1); result="182`n`n"}
    @{name='scan128'; sql=$sql; result=$tsv}
    @{name='scan256'; sql=$sql+$sql; result=$tsv+$tsv}
)
$jobs = foreach ($case in $cases) {
    $dir = (New-Item -ItemType Directory -Path "$dest/$($case.name)").FullName
    [IO.File]::WriteAllText("$dir/scan.sql",$case.sql)
    foreach ($n in 1,8) { [pscustomobject]@{dir=$dir; case=$case; threads=$n} }
}
foreach ($round in 0..$Rounds) {
    if ($round -gt 1) { [array]::Reverse($jobs) }
    foreach ($job in $jobs) {
        $n = $job.threads
        $work = (New-Item -ItemType Directory -Path "$($job.dir)/$n-$round").FullName
        $null = New-Item -ItemType Directory -Path "$work/out"
        Copy-Item -LiteralPath "$inputDir/table.bin" -Destination "$work/out"
        $m = [AccordSample]::Run($work,$exe,[string[]]@('load','../scan.sql'),$n)
        if ($m.Exit -or $m.Error -or [Text.Encoding]::UTF8.GetString($m.Output) -cne "threads=$n`n") {
            throw "执行失败 $work $($m.Error)"
        }
        $actual = [IO.File]::ReadAllBytes("$work/out/results.tsv")
        if ($actual.Length -ne $job.case.result.Length -or [Text.Encoding]::ASCII.GetString($actual) -cne $job.case.result) {
            throw "结果不同 $work"
        }
        Confirm-SqlInput "$work/out/table.bin" $tableHash
        if (Get-ChildItem "$work/out" -Filter '*.part') { throw "存在临时文件 $work" }
        [pscustomobject]@{case=$job.case.name; threads=$n; round=$round; ms=$m.Milliseconds; peakWorkingSet=$m.PeakBytes} |
            Export-Csv -LiteralPath "$dest/samples.csv" -Append
    }
    Write-Host "SQL $round/$Rounds"
}
Confirm-SqlInput $exe $hash
$hash | Set-Content "$dest/compiler-output.sha256"
