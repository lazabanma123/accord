#requires -Version 7.0
# 使用相邻的 G4 工程副本，保留上次结果。每个子套件只写自己的新目录。
param(
    [string]$Batch = (Join-Path $PSScriptRoot '../../../accord-project/G4Batch2-v2'),
    [string]$OutDir
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$Batch = (Resolve-Path -LiteralPath $Batch).Path
if (!$OutDir) { $OutDir = Join-Path $Batch ('run-' + [IO.Path]::GetRandomFileName()) }
$dest = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($OutDir)
if (Test-Path -LiteralPath $dest) { throw "目标已存在，请改用新目录 $dest" }
$null = New-Item -ItemType Directory -Path $dest
Write-Host "本轮输出 $dest"
$cli = Join-Path $PSScriptRoot '../../.lake/build/bin/accord.exe'
$hash = (Get-FileHash -LiteralPath $cli).Hash
foreach ($item in @('base','parallel-ecs','chunks')) {
    $script = if ($item -eq 'base') { 'test.ps1' } else { "$item/test.ps1" }
    & pwsh -NoProfile -File (Join-Path $Batch $script) -OutDir (Join-Path $dest $item)
    if ($LASTEXITCODE) { throw "$item 复验失败，退出码 $LASTEXITCODE" }
    if ((Get-FileHash -LiteralPath $cli).Hash -ne $hash) { throw '复测期间编译器发生变化' }
}
function Read-BatchData([string]$relative) {
    Get-Content -LiteralPath (Join-Path $dest $relative) -Raw | ConvertFrom-Json -AsHashtable
}
$base = Read-BatchData 'base/summary.json'
$ecs = Read-BatchData 'parallel-ecs/summary.json'
$grep = Read-BatchData 'chunks/summary.json'
$tool = Read-BatchData 'base/toolchain.json'
if ($hash -ne $tool.sha256 -or $hash -ne $ecs.compiler -or $hash -ne $grep.compiler) {
    throw '三套验证必须使用同一个编译器'
}
if ($base.Count -ne 15 -or @($base.Values | Where-Object status -ne 'passed').Count) {
    throw '基础验证存在缺项或跳过项'
}
$work = $ecs.observed
if ($work.rounds -ne 120 -or $work.joined -ne 840 -or $work.chunks -ne 960 -or
    !$work.workerEntities -or !$work.workerCandidates) { throw 'ECS 工作量不完整' }
$observed = @($grep.reports | Where-Object { $_.exe -eq 'observed' -and $_.name -eq 'corpus' })
if ($observed.Count -ne 1 -or $observed[0].workers.jobs -ne 131 -or
    $observed[0].workers.joins -ne 131 -or $observed[0].workers.pairs -ne 65) {
    throw '检索会合或等待数不符'
}
# 直接对照常规验收、全量分块、观测版的产物。摘要固定为首次独立复核的内容。
$cases = [ordered]@{
    '182bb4811b6eb712e34e0e09ef076557846d97881146b4e64781e22258f916f7' = @(
        'base/mini-ecs/checkpoint.bin','parallel-ecs/parallel-checkpoint.bin')
    '559df89d003b5957e2ee627a4053b20d688258b630f46f9b8069e5ec8ec3d142' = @(
        'base/mini-ecs/final.bin','base/mini-ecs/resumed.bin',
        'parallel-ecs/parallel-final.bin','parallel-ecs/resumed-final.bin')
    'f3da538e1851d58a126defa114db220913ef7554847f141af638f37026aad836' = @(
        'base/review/threads/full/report.tsv','chunks/serial/corpus/report.tsv',
        'chunks/chunks/corpus/report.tsv','chunks/observed/corpus/report.tsv')
}
foreach ($expected in $cases.Keys) {
    foreach ($file in $cases[$expected]) {
        if ((Get-FileHash -LiteralPath (Join-Path $dest $file)).Hash -ne $expected) {
            throw "跨项目复核失败 $file"
        }
    }
}
$result = [ordered]@{
    compiler = $hash
    revision = $tool.head
    base = $base.Count
    ecs = $work
    grep = $observed[0]
    verified = $cases
}
[IO.File]::WriteAllText((Join-Path $dest 'summary.json'), ($result | ConvertTo-Json -Depth 8) + "`n")
Write-Host "G4 第二批通过，详见 $dest/summary.json"
