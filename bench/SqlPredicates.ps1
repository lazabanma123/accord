#requires -Version 7.4
# 两个副本都复制查询条件向量。只改变七字段 Test 是共享记录，还是重新构造独立记录。
param(
    [Parameter(Mandatory)][string]$RunDir,
    [Parameter(Mandatory)][string]$OutDir,
    [ValidateRange(1,31)][int]$Rounds = 3
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$src = (Resolve-Path "$RunDir/sql").Path
$dest = (New-Item -ItemType Directory -Path $OutDir).FullName
Add-Type -Path "$PSScriptRoot/Sample.cs"
$ac = (Resolve-Path '.lake/build/bin/accord.exe').Path
$envInfo = (Get-Content -Raw -LiteralPath "$RunDir/summary.json" | ConvertFrom-Json).environment
if ((Get-FileHash $ac).Hash -ne $envInfo.accordSHA256) { throw '编译器已改变' }
$prefix = @"
    let local = newPlan().try!();
    let j: usize = 0;
    while j < (vec.len(plan.tests)) {
        let found = vec.get(plan.tests, j);
        match found {
            None => { return Err(10); }
            Some(pred) => {
                let item = @ITEM@;
                let added = vec.try_push(local.tests, item);
                match added { Ok(_) => {} Err(_) => { return Err(3); } }
            }
        }
        j = j + 1;
    }
"@
$variants = [ordered]@{
    shared = 'pred'
    rebuilt = 'Test(pred.col, pred.op, pred.start, pred.stop, pred.num, pred.real, pred.disjoin)'
}
foreach ($name in $variants.Keys) {
    $dir = (New-Item -ItemType Directory -Path "$dest/$name").FullName
    Copy-Item -LiteralPath "$src/src" -Destination $dir -Recurse
    Copy-Item -LiteralPath "$src/host.c","$src/scan.sql" -Destination $dir
    $path = "$dir/src/scan.ac"
    $s = [IO.File]::ReadAllText($path)
    $start = $s.IndexOf('fn scanPages =')
    $at = $s.IndexOf('    let width = vec.len(t.cols);', $start)
    $needle = 'if qualifies(t, data, sql, plan, row * width)'
    if ($start -lt 0 -or $at -lt 0 -or $s.Split($needle,[StringSplitOptions]::None).Length -ne 2) {
        throw 'scanPages 结构改变'
    }
    $s = $s.Replace($needle,'if qualifies(t, data, sql, local, row * width)')
    $s = $s.Insert($at,$prefix.Replace('@ITEM@',$variants[$name]) + "`n")
    [IO.File]::WriteAllText($path,$s)
    & $ac --allow IO --allow Thread --host "$dir/host.c" --build "$dir/query.exe" "$dir/src/main.ac"
    if ($LASTEXITCODE) { throw "无法编译 $name" }
}
$jobs = foreach ($n in 1,8) {
    foreach ($name in $variants.Keys) { [pscustomobject]@{variant=$name; threads=$n} }
}
foreach ($round in 0..$Rounds) {
    if ($round -gt 1) { [array]::Reverse($jobs) }
    foreach ($job in $jobs) {
        $dir = "$dest/$($job.variant)"
        $n = $job.threads
        $work = (New-Item -ItemType Directory -Path "$dir/$n-$round").FullName
        $null = New-Item -ItemType Directory -Path "$work/out"
        Copy-Item -LiteralPath "$src/table.bin" -Destination "$work/out"
        $m = [AccordSample]::Run($work,"$dir/query.exe",[string[]]@('load','../scan.sql'),$n)
        if ($m.Exit -or $m.Error -or [Text.Encoding]::UTF8.GetString($m.Output) -cne "threads=$n`n") {
            throw "运行失败 $work $($m.Error)"
        }
        if ((Get-FileHash "$work/out/results.tsv").Hash -ne '174B31CC6C5D1DB756D160267C27727E2CBAD074019F89D602A878704601449F' -or
            (Get-FileHash "$work/out/table.bin").Hash -ne '0C7ADED550C3A6FE3AF8E837B208B00CE7121761325B99D146BA7020E78E5F47' -or
            (Get-ChildItem "$work/out" -Filter '*.part')) { throw "结果不同 $work" }
        [pscustomobject]@{case=$job.variant; threads=$n; round=$round; ms=$m.Milliseconds; peakWorkingSet=$m.PeakBytes} |
            Export-Csv -LiteralPath "$dest/samples.csv" -Append
        Write-Host "$round $n $($job.variant) $($m.Milliseconds)"
    }
}
