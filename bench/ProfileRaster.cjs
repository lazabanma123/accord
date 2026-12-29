#!/usr/bin/env node
'use strict';

// 从仓库根目录用 x64 Developer PowerShell 运行 node bench/ProfileRaster.cjs。
// 在新目录保存源码副本、可执行文件、各轮原始输出和通过逐字节校验后的报告。
// 计时仅覆盖全尺寸首帧。细分版按三角形取时，不能把它的帧时间当作普通版成绩。
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const crypto = require('node:crypto');
const { spawnSync } = require('node:child_process');
const { parseArgs } = require('node:util');

const formal = path.resolve(__dirname, '..');
const { values } = parseArgs({ options: {
    project: { type: 'string' }, compiler: { type: 'string' }, reference: { type: 'string' },
    out: { type: 'string' }, rounds: { type: 'string', default: '3' }
} });
const project = path.resolve(values.project ?? path.join(formal, '../accord-project/G4Batch4/tiny-renderer'));
const compiler = path.resolve(values.compiler ?? path.join(formal, '.lake/build/bin/accord.exe'));
const reference = path.resolve(values.reference ?? path.join(project, '../../tiny-renderer/out/scene.bmp'));
const rounds = Number(values.rounds);
if (process.platform !== 'win32' || process.arch !== 'x64' || !process.env.LIB || !process.env.INCLUDE)
    throw Error('需要 Windows x64 Developer PowerShell 和项目的 Lean 工具链');
if (!Number.isSafeInteger(rounds) || rounds < 1) throw Error('--rounds 需要正整数');
const bmp = fs.readFileSync(reference);
if (bmp.length !== 1843254 || bmp.toString('ascii', 0, 2) !== 'BM') throw Error('需要原场景 960×640 的参考 BMP');
const out = values.out ? path.resolve(values.out) : fs.mkdtempSync(path.join(os.tmpdir(), 'accord-raster-'));
if (values.out) fs.mkdirSync(out);
console.log(out);

function digest(data) { return crypto.createHash('sha256').update(data).digest('hex'); }
function run(cmd, args, log) {
    const proc = spawnSync(cmd, args, { cwd: formal, encoding: 'utf8', windowsHide: true, timeout: 300000 });
    if (proc.error) throw proc.error;
    fs.writeFileSync(log + '.stdout', proc.stdout);
    fs.writeFileSync(log + '.stderr', proc.stderr);
    if (proc.status !== 0) throw Error(cmd + ' exit=' + proc.status + '\n' + proc.stderr);
    return proc.stdout;
}

// 只定位 Accord 中的具名操作和原宿主报告函数。源码结构变动时显式失败。
function edit(file, changes) {
    let text = fs.readFileSync(file, 'utf8').replaceAll('\r\n', '\n');
    for (const [key, replacement] of changes) {
        if (text.split(key).length !== 2) throw Error(file + ' 需要唯一分段位置 ' + key);
        text = text.replace(key, replacement);
    }
    fs.writeFileSync(file, text);
}

const stages = ['clearDepth', 'clearColor', 'mirrorCoral', 'mirrorJade', 'mirrorGold',
    'mirrorViolet', 'resetDepth', 'floor', 'coral', 'jade', 'gold', 'violet'];
const parts = ['transform', 'clip', 'fill'];
const faces = [0, 0, 6240, 6912, 6240, 8, 0, 2, 6240, 6912, 6240, 8];

// 复用 host.c 的 QPC 频率。输出延至已完成写盘的 render_report。
const counters = String.raw`
static int profile_step, edge_step;
static int64_t profile_at, edge_at;
static int64_t stage_ticks[12], part_ticks[12][3];
static int triangles[12];

void accord_host_profile_stage(int32_t event) {
    const int sequence[] = {0,1,2,3,4,5,6,7,8,3,4,5,6};
    int64_t now;
    if (render_active != 10 || profile_step >= 13 || sequence[profile_step] != event ||
        edge_step != 0 || !QueryPerformanceCounter(&now)) abort();
    if (profile_step) stage_ticks[profile_step - 1] = now - profile_at;
    profile_at = now;
    ++profile_step;
}

void accord_host_profile_edge(int32_t event) {
    int64_t now;
    if (event != edge_step || profile_step < 1 || profile_step > 12 ||
        !QueryPerformanceCounter(&now)) abort();
    int idx = profile_step - 1;
    if (event) part_ticks[idx][event - 1] += now - edge_at;
    if (event == 3) ++triangles[idx];
    edge_at = now;
    edge_step = (event + 1) % 4;
}
void accord_host_profile_clipped(void) { accord_host_profile_edge(2); }

static void profile_report(void) {
    if (render_frames != 1 || profile_step != 13 || edge_step) abort();
    printf("qpc=%lld\n", (long long)render_frequency);
    for (int i = 0; i < 12; ++i)
        printf("stage=%d ticks=%lld triangles=%d transform=%lld clip=%lld fill=%lld\n",
               i, (long long)stage_ticks[i], triangles[i], (long long)part_ticks[i][0],
               (long long)part_ticks[i][1], (long long)part_ticks[i][2]);
}
`;

// 原帧已写盘后再跑同一网格上的三个独立循环，不把它们算进帧耗时。
// 传出汇总值，避免整个循环被消掉。grid 仅供估量循环和生成样本的开销。
const shaders = ['grid', 'checker', 'studio'];
const probe = String.raw`
static int64_t probe_start;
void accord_host_profile_begin(void) {
    if (render_active != -1 || !QueryPerformanceCounter(&probe_start)) abort();
}
void accord_host_profile_end(uint64_t bits) {
    int64_t now;
    if (!QueryPerformanceCounter(&now)) abort();
    printf("probe=%lld sum=%016llx\n", (long long)(now - probe_start), (unsigned long long)bits);
}
`;
function shadeLoop(expr) {
    return `    {
        let sum = 0.0;
        let y: usize = 0;
        profile_begin();
        while y < 512 {
            let z = (to_real(y)) / 64.0 - 6.0;
            let x: usize = 0;
            while x < 512 {
                let p = Vec3((to_real(x)) / 64.0 - 4.0, 0.0, z);
                let color = ${expr};
                sum = sum + color.x + color.y + color.z;
                x = x + 1;
            }
            y = y + 1;
        }
        profile_end(f64_to_bits(sum));
    }
`;
}
function instrumentShaders(dir) {
    const loops = shadeLoop('p')
        + shadeLoop('checker(p, eye, base, 0.92, floor_light)')
        + shadeLoop('studio(p, Vec3(p.x, 1.0, p.z), eye, base, 0.15, light, side)');
    const shader = `
extern "C" fn profile_begin: () -> () with IO;
extern "C" fn profile_end: (u64) -> () with IO;
fn profile_shaders = () -> () {
    let eye = Vec3(0.0, 3.05, 8.3);
    let base = Vec3(0.89, 0.046, 0.028);
    let floor_light = unit(Vec3(0.55, 0.78, 0.5));
    let light = unit(Vec3(-0.55, 0.78, 0.5));
    let side = unit(Vec3(0.9, 0.45, -0.65));
` + loops + '    ()\n}\n';
    edit(path.join(dir, 'src/main.ac'), [
        ['import std.platform.io;', 'import std.platform.io;\nimport shader;'],
        ['fn draw_scene =', shader + '\nfn draw_scene ='],
        ['render_report(submitted);', 'render_report(submitted);\n    profile_shaders();']
    ]);
    fs.appendFileSync(path.join(dir, 'host.c'), probe);
}

function instrument(dir, detail) {
    const host = 'void accord_host_render_report(size_t submitted) {';
    edit(path.join(dir, 'host.c'), [[host, counters + host + '\n    profile_report();']]);
    const decl = name => 'extern "C" fn ' + name + ': (i32) -> () with IO;\n';
    const changes = [
        ['fn pose =', decl('profile_stage') + (detail ? decl('profile_edge') : '') + 'fn pose ='],
        ['clear_depth(depth);\n    let y:', 'clear_depth(depth);\n    profile_stage(1);\n    let y:'],
        ['clear(rgb, depth, w, h);', 'profile_stage(0);\n    clear(rgb, depth, w, h);\n    profile_stage(2);'],
        ['let floor = draw', 'profile_stage(7);\n    let floor = draw'],
        ['let normal = objects', 'profile_stage(8);\n    let normal = objects'],
        ['let jade = draw', 'profile_stage(3);\n    let jade = draw'],
        ['let gold = draw', 'profile_stage(4);\n    let gold = draw'],
        ['let violet = draw', 'profile_stage(5);\n    let violet = draw'],
        ['coral + jade + gold + violet', 'profile_stage(6);\n    coral + jade + gold + violet']
    ];
    if (detail) {
        const fill = 'clip_and_fill(rgb, depth, s, w, h, mirror, eye, mode, base, parameter);';
        changes.push(['let j: usize = 0;\n        while j < 9', 'profile_edge(0);\n        let j: usize = 0;\n        while j < 9'],
            [fill, 'profile_edge(1);\n        ' + fill + '\n        profile_edge(3);']);
        edit(path.join(dir, 'src/fill.ac'), [
            ['pub fn rgb_at =', 'extern "C" fn profile_clipped: () -> () with IO;\npub fn rgb_at ='],
            ['let n = clip_triangle(s);', 'let n = clip_triangle(s);\n    profile_clipped();']
        ]);
    }
    edit(path.join(dir, 'src/raster.ac'), changes);
}


const total = xs => xs.reduce((a, b) => a + b, 0);
function parseFrame(kind, text) {
    text = text.replaceAll('\r', '');
    const frame = Number(text.match(/^phase=frame n=1 ms=(\d+\.\d+)$/m)?.[1]);
    if (!/^submitted=38802$/m.test(text) || !(frame > 0) || text.match(/^phase=frame /gm).length !== 1)
        throw Error(kind + ' 需单帧并提交 38802 个三角形');
    if (kind === 'plain') return { frame };
    const frequency = Number(text.match(/^qpc=(\d+)$/m)?.[1]);
    const rows = [...text.matchAll(/^stage=(\d+) ticks=(\d+) triangles=(\d+) transform=(\d+) clip=(\d+) fill=(\d+)$/gm)];
    if (!(frequency > 0) || rows.length !== stages.length) throw Error(kind + ' 分段数目或时钟错误');
    const ms = ticks => ticks * 1000 / frequency;
    const sections = rows.map((row, i) => {
        const [index, ticks, triangles, transform, clip, fill] = row.slice(1).map(Number);
        if (index !== i || triangles !== (kind === 'triangles' ? faces[i] : 0)
                || transform + clip + fill > ticks)
            throw Error(kind + ' 计时或三角形数不符 ' + stages[i]);
        return { name: stages[i], elapsed: ms(ticks), triangles,
            transform: ms(transform), clip: ms(clip), fill: ms(fill) };
    });
    const times = sections.map(section => section.elapsed);
    if (total(times) > frame + 0.001) throw Error('分段计时超过帧总时间');
    const groups = { clear: times[0] + times[1] + times[6], mirror: total(times.slice(2, 6)),
        floor: times[7], objects: total(times.slice(8)) };
    const detail = {};
    if (kind === 'triangles')
        for (const part of parts) detail[part] = total(sections.map(section => section[part]));
    if (kind !== 'triangles') return { frame, groups, sections };
    const probes = [...text.matchAll(/^probe=(\d+) sum=([0-9a-f]{16})$/gm)];
    if (probes.length !== shaders.length) throw Error('缺少着色探针');
    const checksums = probes.map(probe => probe[2]).join(',');
    if (report.warmup.triangles && report.warmup.triangles.checksums !== checksums)
        throw Error('着色网格汇总值不一致');
    const shader = Object.fromEntries(shaders.map((name, i) => [name, ms(Number(probes[i][1]))]));
    return { frame, groups, detail, sections, shader, checksums };
}

const report = {
    project, compiler, compilerHash: digest(fs.readFileSync(compiler)), reference,
    referenceHash: digest(bmp), cpu: os.cpus()[0]?.model, rounds, units: 'ms',
    warmup: {}, runs: []
};
const kinds = ['plain', 'stages', 'triangles'];
const plain = path.join(out, 'plain');
for (const kind of kinds) {
    const dir = path.join(out, kind);
    const source = kind === 'plain' ? project : plain;
    fs.mkdirSync(dir);
    fs.cpSync(path.join(source, 'src'), path.join(dir, 'src'), { recursive: true });
    for (const f of ['host.c', 'gem.obj']) fs.copyFileSync(path.join(source, f), path.join(dir, f));
    if (kind !== 'plain') instrument(dir, kind === 'triangles');
    if (kind === 'triangles') instrumentShaders(dir);
    console.log('build', kind);
    run(compiler, ['--allow', 'IO', '--host', path.join(dir, 'host.c'), '--build',
        path.join(dir, 'frame.exe'), path.join(dir, 'src/main.ac')], path.join(dir, 'build'));
}
if (digest(fs.readFileSync(compiler)) !== report.compilerHash) throw Error('编译器在构建期间发生变化');

// 每次测同一全尺寸首帧，轮换运行顺序。第 0 轮同样核对 BMP，但不计入中位数。
for (let i = 0; i <= rounds; ++i) {
    const trial = i === 0 ? report.warmup : {};
    for (let k = 0; k < kinds.length; ++k) {
        const kind = kinds[(k + i) % kinds.length];
        const dir = path.join(out, kind);
        const log = path.join(dir, 'round' + i);
        const stdout = run(path.join(dir, 'frame.exe'), [path.join(dir, 'gem.obj'), log + '.bmp', '1'], log);
        if (!fs.readFileSync(log + '.bmp').equals(bmp)) throw Error(log + '.bmp 与参考图不符');
        trial[kind] = parseFrame(kind, stdout);
        console.log(i, kind, trial[kind].frame);
    }
    if (i) report.runs.push(trial);
}

function median(get) {
    const xs = report.runs.map(get).sort((a, b) => a - b);
    return (xs[Math.floor(rounds / 2)] + xs[Math.floor((rounds - 1) / 2)]) / 2;
}
function summarize(keys, get) {
    return Object.fromEntries(keys.map(key => [key, median(run => get(run)[key])]));
}
report.median = {
    frame: Object.fromEntries(kinds.map(kind => [kind, median(run => run[kind].frame)])),
    groups: summarize(['clear', 'mirror', 'floor', 'objects'], run => run.stages.groups),
    detail: summarize(parts, run => run.triangles.detail),
    shader: summarize(shaders, run => run.triangles.shader),
    sections: stages.map((name, i) => ({
        name, faces: faces[i], coarse: median(run => run.stages.sections[i].elapsed),
        fine: median(run => run.triangles.sections[i].elapsed),
        ...summarize(parts, run => run.triangles.sections[i])
    }))
};
fs.writeFileSync(path.join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
console.log('参考 BMP SHA-256', report.referenceHash);
console.log('单帧中位数 (ms) 各计时版本独立统计', report.median.frame);
console.log('每帧 13 次取时 (ms)', report.median.groups);
console.log('每三角形 4 次额外取时 (ms)，fill 含投影、深度、覆盖与着色', report.median.detail);
console.table(report.median.sections);
console.log('独立 512×512 样本 (ms)，含循环与汇总，不计入原帧', report.median.shader);
