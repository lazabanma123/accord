#requires -Version 7.4
# 在仓库根目录下运行。读取 CellsCompare.ps1 第 74、75 轮对照的长组产物，仅写入新目录。
param(
    [Parameter(Mandatory)][string]$Inputs,
    [Parameter(Mandatory)][string]$OutDir,
    [ValidateRange(1,99)][int]$Rounds = 21
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
if (!$IsWindows -or [Runtime.InteropServices.RuntimeInformation]::ProcessArchitecture -ne 'X64') {
    throw '需要 Windows x64'
}
if (!$env:INCLUDE -or !$env:LIB) {
    $finder = "${env:ProgramFiles(x86)}/Microsoft Visual Studio/Installer/vswhere.exe"
    $vs = & $finder -latest -products '*' -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath
    if ($LASTEXITCODE -or !$vs) { throw '需要 VS C++ 工具和 Windows SDK' }
    & "$vs/Common7/Tools/Launch-VsDevShell.ps1" -Arch amd64 -HostArch amd64 -SkipAutomaticLocation | Out-Null
}
Add-Type -Path './bench/Sample.cs'
$lean = & lean --print-prefix
if ($LASTEXITCODE -or !$lean) { throw '找不到项目指定的 Lean' }
$flags = @('-std=c11','-pedantic-errors','-Wall','-Wextra','-Werror','-O2',
    '--target=x86_64-pc-windows-msvc','-isystem',"$lean/include/clang")
function Edit-CellsSource([string]$Source, [string]$From, [string]$To) {
    if ($Source.Split($From, [StringSplitOptions]::None).Count -ne 2) { throw "替换位置不唯一 $From" }
    $Source.Replace($From, $To)
}

# Only the pinned Cells C has these names, initialized values, loop bounds and effects.
function Set-CellsView([string]$Source) {
    $start = "    for (;;) {`n        ac_value t25 ="
    $s = Edit-CellsSource $Source $start (@'
    ac_cell view;
    ac_cell *active = NULL;
    if (r3) { view = *r3; active = &view; }
'@ + "`n" + $start)
    $s = Edit-CellsSource $s 'ac_fn5(r3, t30' 'ac_fn5(active, t30'
    Edit-CellsSource $s 'ac_fn6(&r3, &v5' 'ac_fn6(&active, &v5'
}

function Merge-CellsLayout([string]$Source) {
    Edit-CellsSource $Source @'
    ac_check_buffer(p, stride, alignment);
    if (index.neg || index.bits >= p->length) ac_fail("BOUNDS");
    if (p->dense_stride != stride) ac_fail("BUFFER");
'@ @'
    if (!p || !stride) ac_fail("BUFFER");
    int valid = (!p->value.cursor) & (p->value.alignment >= alignment) & (p->length <= p->value.bits / stride);
    if (!(valid & (p->dense_stride == stride))) {
        if (!valid) ac_fail("BUFFER");
        if (index.neg || index.bits >= p->length) ac_fail("BOUNDS");
        ac_fail("BUFFER");
    }
    if (index.neg || index.bits >= p->length) ac_fail("BOUNDS");
'@
}

# 只有这个样本能从源码直接确定 i 在 [0,1024)，且没有其他操作可以修改缓冲区头。
# 外层条件只判断是否走快路，不抛错。范围或布局未知时回到原循环。
function Add-CellsGuard([string]$Source) {
    $start = $Source.IndexOf("    for (;;) {`n        ac_value t25 =", [StringComparison]::Ordinal)
    $end = $Source.IndexOf('    ac_value t77 =', [StringComparison]::Ordinal)
    if ($start -lt 0 -or $end -le $start) { throw 'Missing Cells loop' }
    $loop = $Source.Substring($start, $end - $start)
    $test = @'
    if (r3 && r3->items && r3->capacity >= r3->length && !v5.neg && v5.bits >= 1024 && r3->length >= 1024 &&
        !r3->value.cursor && r3->value.alignment >= 8 &&
        r3->length <= r3->value.bits / 32 && r3->dense_stride == 32 &&
        !ac_rc_key(r3->value)) {
    unsigned char *rows = (unsigned char *)r3->items;
'@
    $fast = Edit-CellsSource $loop '            ac_fn5(r3, t30, t31, ac_scratch);' @'
            (void)t30;
            unsigned char *ptr = rows + t31.bits * 32;
            ac_value n = ac_load_number(ptr + 16, 8, 1);
            ac_scratch[0] = (ac_slot){.v = ac_num(0, 0)};
            ac_scratch[1] = (ac_slot){.v = ac_inline_record(4, (ac_value[]){
                ac_load_number(ptr, 8, 0), ac_load_number(ptr + 8, 8, 0),
                n, ac_load_number(ptr + 24, 8, 0)}, (unsigned)n.neg << 2)};
            ac_scratch[2] = (ac_slot){.v = ac_pack(0, NULL)};
'@
    $fast = Edit-CellsSource $fast '                ac_value t62 = ac_fn6(&r3, &v5, t60, t61);' @'
                unsigned char *dest = rows + t60.bits * 32;
                if (t61.small_count != 4) ac_fail("FIELD");
                ac_array_write(dest, 8, t61.bits);
                ac_array_write(dest + 8, 8, t61.alignment);
                ac_array_write(dest + 16, 8, t61.cursor);
                ac_array_write(dest + 24, 8, t61.fourth);
                ac_drop(t61);
                ac_value t62 = ac_num(1, 0);
'@
    Edit-CellsSource $Source $loop ($test + "`n" + $fast + "    } else {`n" + $loop + "    }`n")
}


# 只对齐更新公式里的检查。循环计数、容器和分配错误仍按手写 C 处理。
function Add-CellsArithmetic([string]$Source) {
    $s = Edit-CellsSource $Source 'int main(void) {' @'
static void overflow(void) {
    fprintf(stderr, "OVERFLOW\n");
    exit(1);
}
static int64_t add(int64_t a, int64_t b) {
    int64_t result;
    if (__builtin_add_overflow(a, b, &result)) overflow();
    return result;
}
static size_t advance(size_t a, size_t b) {
    size_t result;
    if (__builtin_add_overflow(a, b, &result)) overflow();
    return result;
}
static double canonical(double x) {
    if (__builtin_expect(x != x, 0)) return __builtin_nan("");
    return x;
}
static int64_t truncate_checked(double x) {
    if (!(x >= -0x1p63 && x < 0x1p63)) overflow();
    return (int64_t)x;
}
int main(void) {
'@
    Edit-CellsSource $s @'
            int64_t width = (int64_t)(c.stop - c.start);
            double value = c.real * 0.5 + (double)c.num * 0.25;
            int64_t num = (c.num + (int64_t)value + width) % 1009;
            cells[i] = (Cell){c.stop, c.stop + 1 + c.start % 13, num, value};
            total += (int64_t)(value * 4.0);
'@ @'
            if (c.stop < c.start) overflow();
            int64_t width = (int64_t)(c.stop - c.start);
            double value = canonical(canonical(c.real * 0.5) + canonical((double)c.num * 0.25));
            int64_t num = add(add(c.num, truncate_checked(value)), width) % 1009;
            cells[i] = (Cell){c.stop, advance(advance(c.stop, 1), c.start % 13), num, value};
            total = add(total, truncate_checked(canonical(value * 4.0)));
'@
}

function Read-CellsInput([string]$File, [string]$Hash) {
    $p = Join-Path $Inputs $File
    $source = [IO.File]::ReadAllText((Resolve-Path -LiteralPath $p).Path).Replace("`r","")
    $digest = [Security.Cryptography.SHA256]::HashData([Text.Encoding]::UTF8.GetBytes($source))
    if ([Convert]::ToHexString($digest) -ne $Hash) { throw "Expected pinned Cells input $File" }
    $source
}

$current = Read-CellsInput 'after-12288.c' '09BC3BBF9962D86D2131166F1E27298302C5F6FDE03B4959A1D4D02FC6EF6287'
$base = Read-CellsInput 'before-12288.c' '7DDBB48DA2AC5B84438E42FE19DBBFBEEE732E09484E44D95E863F56B5C66070'
$hand = Read-CellsInput 'hand-12288.c' '1BC7EDFB440585377F7DEBF11A8111D06CF0FAA0BFF8BFE54816207B12D6F154'
$view = Set-CellsView $base
$wrap = $base.Replace(', AC_ADD);', ', AC_WRAP);')
$sources = [ordered]@{
    base = $base
    wrap = $wrap
    view = $view
    merged = Merge-CellsLayout $view
    guard = Add-CellsGuard $base
    both = Add-CellsGuard $wrap
    current = $current
    currentGuard = Add-CellsGuard $current
    currentMerged = Merge-CellsLayout (Set-CellsView $current)
    checked = Add-CellsArithmetic $hand
    hand = $hand
}
$dest = (New-Item -ItemType Directory -Path $OutDir).FullName
$names = @($sources.Keys)
function Build-CellsCase([string]$Stem, [string]$Source) {
    [IO.File]::WriteAllText("$stem.c",$Source,[Text.UTF8Encoding]::new($false))
    & "$lean/bin/clang.exe" @flags -S "$stem.c" -o "$stem.s"
    if ($LASTEXITCODE) { throw "assembly $stem" }
    & "$lean/bin/clang.exe" @flags -c "$stem.c" -o "$stem.obj"
    if ($LASTEXITCODE) { throw "compile $stem" }
    & "$lean/bin/lld.exe" -flavor link /nologo /defaultlib:libcmt /defaultlib:oldnames "/out:$stem.exe" "$stem.obj"
    if ($LASTEXITCODE) { throw "link $stem" }
}

function Test-CellsGuard([string]$Source, [string]$Name) {
    $init = '    v15 = ac_num(UINT64_C(0), 0);'
    $s = Edit-CellsSource $Source $init ($init + "`n" + @'
    switch (probe) {
    case 1: r3->value.cursor = 1; break;
    case 2: r3->length = 0; r3->dense_stride = 1; break;
    case 3: v5.bits = 0; r3->value.cursor = 1; break;
    case 4: v15.bits = 12288; r3->value.cursor = 1; break;
    case 5: ac_array_write((unsigned char *)r3->items + 24, 8, UINT64_C(0xfff8000000000042)); break;
    case 6: ac_array_write((unsigned char *)r3->items + 16, 8, INT64_MAX); break;
    }
'@)
    $s = Edit-CellsSource $s 'int main(void) {' 'int main(int argc, char **argv) { if (argc == 2) probe = atoi(argv[1]);'
    $stem = "$dest/test-$Name"
    Build-CellsCase $stem ("static int probe;`n" + $s)
    $want = @('579154054','BUFFER','BOUNDS','-1','0','OVERFLOW','OVERFLOW')
    foreach ($id in 0..6) {
        $p = [AccordSample]::Run($dest, "$stem.exe", [string[]]@("$id"), 0)
        $text = [Text.Encoding]::UTF8.GetString($p.Output)
        $errorCase = $id -in 1,2,5,6
        $line = $want[$id] + "`r`n"
        if ($p.Exit -ne [int]$errorCase -or ($errorCase -and ($text -or $p.Error -cne $line)) -or
            (!$errorCase -and ($p.Error -or $text -cne $line))) { throw "$Name probe $id failed: $text $($p.Error)" }
    }
}

foreach ($name in $names) {
    Build-CellsCase "$dest/$name" $sources[$name]
}
# 变更仅在探针中注入。所有计时产物仍使用完整的 1024 个元素和 12288 轮。
foreach ($name in 'base','guard','merged','current','currentGuard','currentMerged') {
    Test-CellsGuard $sources[$name] $name
}

# -1 和 0 是两次预热。每轮轮换起点，预热也核对输出。
$samples = foreach ($round in -1..$Rounds) {
    for ($i = 0; $i -lt $names.Count; ++$i) {
        $name = $names[($round+$names.Count+$i) % $names.Count]
        $p = [AccordSample]::Run($dest, "$dest/$name.exe", [string[]]@(), 0)
        $text = [Text.Encoding]::UTF8.GetString($p.Output)
        if ($p.Exit -or $p.Error -or $text -cne "579154054`r`n") {
            throw "$name round=$round exit=$($p.Exit) stdout=$text stderr=$($p.Error)"
        }
        [pscustomobject]@{variant=$name; round=$round; ms=$p.Milliseconds; checksum=$text.Trim()}
    }
}
$samples | Export-Csv -LiteralPath "$dest/samples.csv"
$stats = foreach ($bucket in $samples | Where-Object round -GT 0 | Group-Object variant) {
    $group = $bucket.Group
    $ms = @($group.ms | Sort-Object)
    [pscustomobject]@{
        variant=$group[0].variant; rounds=$Rounds
        medianMs=($ms[($Rounds - 1) -shr 1] + $ms[$Rounds -shr 1]) / 2
        minMs=$ms[0]; maxMs=$ms[-1]; checksum=$group[0].checksum
    }
}
$stats | Export-Csv -LiteralPath "$dest/summary.csv"
$stats | Format-Table -AutoSize
