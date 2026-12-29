#requires -Version 7.4
# Run from the repository root in an x64 Developer PowerShell with the external G4Batch4 evidence.
param(
    [Parameter(Mandatory)][string]$Output,
    [string]$Batch = "$PSScriptRoot/../../accord-project/G4Batch4",
    [switch]$Full,
    [switch]$Compare
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$root = (Resolve-Path -LiteralPath $Batch).Path
$ray = "$root/parallel-raytracer"
$dest = (New-Item -Path $Output -ItemType Directory).FullName
$env:ACCORD2 = (Resolve-Path "$PSScriptRoot/../.lake/build/bin/accord.exe").Path
$env:LEAN_ROOT = (& lean --print-prefix)
Copy-Item "$ray/src", "$ray/tests", "$ray/clock.c" -Destination $dest -Recurse

# Keep the original scene, channel curve, f32 quantization and all oracle code.
# Adapt just the scalar functions between sat() and rounded32().
$path = "$dest/src/scalar.ac"
$original = Get-Content -LiteralPath $path -Encoding utf8 -Raw
$start = $original.IndexOf('pub fn absReal =')
$stop = $original.IndexOf('// Round finite positive normal values')
if ($start -lt 0 -or $stop -le $start) { throw 'G4Batch4 scalar adaptation points changed' }
$replacement = @'
pub fn absReal = x: f64 -> f64 { math.abs x }
pub fn floorInt = x: f64 -> i64 { f64_to_i64 (math.floor x) }
pub fn squareRoot = x: f64 -> f64 { math.sqrt x }
pub fn halfTangent = degrees: f64 -> f64 {
    math.tan_reduced (degrees * 3.141592653589793 / 360.0)
}
pub fn azimuth = (x: f64, z: f64) -> f64 { math.atan2 x z }
pub fn attenuation = x: f64 -> f64 {
    if x < -708.0 { return 0.0; }
    math.exp x
}
fn transfer = x: f64 -> f64 { math.exp ((math.log x) * (1.0 / 2.2)) }
'@
$source = @('import std.numeric.math;', $original.Substring(0, $start), $replacement, $original.Substring($stop))
Set-Content -LiteralPath $path -Encoding utf8 -Value $source
& "$dest/tests/precision.ps1" -Output "$dest/precision"
$thread = @('--allow', 'Thread')
foreach ($mode in @('interpreter', 'native')) {
    $options = $thread
    if ($mode -eq 'native') { $options += '--native' }
    $result = & $env:ACCORD2 @options "$dest/src/workerChecks.ac"
    if ("$result" -ne '42') { throw "$mode worker result $result" }
    Write-Output "$mode worker $result"
}
$exe = "$dest/trace.exe"
& $env:ACCORD2 @thread --allow IO --host "$dest/clock.c" --build $exe "$dest/src/main.ac"
$expected = Get-Content -Raw -Encoding utf8 "$root/out/parallel-raytracer/tests/summary.json" | ConvertFrom-Json
$cases = @('soft1','soft8','hard8')
foreach ($case in $cases) {
    $sample = $expected.images.$case
    $name = if ($sample.shadow -eq 'soft') { 'raytrace.bmp' } else { 'hard.bmp' }
    $sizes = if ($Full) { @('small','full') } else { @('small') }
    foreach ($size in $sizes) {
        $hash = $sample.sha256
        if ($size -eq 'full') {
            $hash = (Get-FileHash -LiteralPath "$root/out/parallel-raytracer/run/$case-1/$name").Hash
        }
        $cwd = New-Item -Path "$dest/$case-$size" -ItemType Directory
        Push-Location $cwd
        try {
            $time = & $exe 37 $sample.shadow $sample.lanes $size
            $actual = (Get-FileHash -LiteralPath $name).Hash
            if ($hash -ne $actual) { throw "$case $size expected $hash, got $actual" }
            Write-Output "$case $size $time $actual"
        } finally {
            Pop-Location
        }
    }
}

# Same compiler, host and full inputs. Warm up once before three alternating pairs.
if ($Compare) {
    $before = "$dest/original.exe"
    & $env:ACCORD2 @thread --allow IO --host "$dest/clock.c" --build $before "$ray/src/main.ac"
    $expectedHash = (Get-FileHash -LiteralPath "$root/out/parallel-raytracer/run/soft8-1/raytrace.bmp").Hash
    foreach ($round in 0..3) {
        $order = if ($round % 2) { @('original','trace') } else { @('trace','original') }
        foreach ($variant in $order) {
            $cwd = New-Item -Path "$dest/$variant-$round" -ItemType Directory
            Push-Location $cwd
            try {
                $time = & "$dest/$variant.exe" 37 soft 8 full
                $hash = (Get-FileHash -LiteralPath 'raytrace.bmp').Hash
                if ($hash -ne $expectedHash) { throw "$variant $round unexpected hash $hash" }
                Write-Output "$variant $round $time"
            } finally {
                Pop-Location
            }
        }
    }
}
