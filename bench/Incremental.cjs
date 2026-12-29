#!/usr/bin/env node
'use strict';

// 在仓库根目录的 x64 Developer PowerShell 运行 node bench/Incremental.cjs。
// 只读相邻的 G4Batch5/6。仅使用可信的工程副本，key.c 会编译执行。
const assert = require('node:assert/strict');
const { spawn, spawnSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const fs = require('node:fs');
const os = require('node:os');
const { join, resolve } = require('node:path');
const { createInterface } = require('node:readline');
const { parseArgs } = require('node:util');

const { values } = parseArgs({ options: {
    compiler: { type: 'string', default: '.lake/build/bin/accord.exe' },
    projects: { type: 'string', default: '../accord-project' },
    native: { type: 'boolean', default: false }, out: { type: 'string' }, rounds: { type: 'string', default: '5' }
} });
const compiler = resolve(values.compiler);
const projects = resolve(values.projects);
const rounds = Number(values.rounds);
if (!Number.isSafeInteger(rounds) || rounds < 1) throw Error('--rounds 需要正整数');
if (process.platform !== 'win32' || process.arch !== 'x64' || !process.env.LIB || !process.env.INCLUDE)
    throw Error('需要 Windows x64 Developer PowerShell 和项目指定的 Lean 工具链');
const out = values.out ? resolve(values.out) : fs.mkdtempSync(join(os.tmpdir(), 'accord-incremental-'));
if (values.out) fs.mkdirSync(out);
console.log(out);

const cases = [
    {
        name: 'mini-http', batch: 'G4Batch5', files: 3, args: ['--allow', 'IO', '--emit-c', 'route.ac'],
        module: 'protocol.ac', from: 'if length > 65536', to: 'if length > 65535'
    },
    {
        name: 'live-synth', batch: 'G4Batch6', files: 4, args: ['--emit-lib', 'engine.ac'],
        module: 'keyboard.ac', from: 'if code == 65 { return 1; }', to: 'if code == 66 { return 1; }'
    }
];
const phases = ['before', 'same', 'edit', 'sameEdit', 'restore'];
const options = { windowsHide: true, timeout: 120000 };
const hash = bytes => createHash('sha256').update(bytes).digest('hex');

function run(cwd, exe, args, expected = 0) {
    const start = performance.now();
    const proc = spawnSync(exe, args, { cwd, ...options, maxBuffer: 64 << 20 });
    const ms = performance.now() - start;
    if (proc.error) throw proc.error;
    assert.equal(proc.status, expected, [cwd, exe, ...args, proc.status, proc.stderr].join(' '));
    return { ms, stdout: proc.stdout, stderr: proc.stderr, exit: proc.status };
}

const lean = run(process.cwd(), 'lean', ['--print-prefix']).stdout.toString().trim();
// --build 会在独立工程目录中查找 lean。固定当前项目的版本，避免使用系统默认工具链。
if (values.native) {
    process.env.ELAN_TOOLCHAIN = fs.readFileSync('lean-toolchain', 'utf8').trim();
    process.env.PATH = join(lean, 'bin') + ';' + process.env.PATH;
}
const clang = join(lean, 'bin/clang.exe');
const lld = join(lean, 'bin/lld.exe');
const flags = ['-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-pedantic-errors',
    '--target=x86_64-pc-windows-msvc', '-isystem', join(lean, 'include/clang')];

function native(cwd, sample, edited, code, reference) {
    fs.writeFileSync(join(cwd, 'generated.c'), code);
    const compile = (file, obj) => run(cwd, clang, [...flags, '-c', file, '-o', obj]).ms;
    const clangMs = compile('generated.c', 'app.obj');
    const objects = ['app.obj'];
    let headerMs, hostMs;
    if (sample.name === 'live-synth') {
        const header = run(cwd, compiler, ['--emit-header', 'engine.ac']);
        headerMs = header.ms;
        reference.header ??= header.stdout;
        assert(header.stdout.equals(reference.header), '按键改动不应改变 C 接口');
        fs.writeFileSync(join(cwd, 'engine.h'), header.stdout);
        hostMs = compile('key.c', 'key.obj');
        objects.push('key.obj');
    }
    const linkMs = run(cwd, lld, ['-flavor', 'link', '/nologo', '/out:probe.exe',
        '/defaultlib:libcmt', '/defaultlib:oldnames', ...objects]).ms;
    const exe = join(cwd, 'probe.exe');
    if (sample.name === 'live-synth') {
        const proc = run(cwd, exe, []);
        const result = proc.stdout.toString().trimEnd().split(/\r?\n/);
        assert.deepEqual(result, edited ? ['65=0', '66=1', '83=2'] : ['65=1', '66=0', '83=2']);
        return { clangMs, headerMs, hostMs, linkMs, runMs: proc.ms, result: result.join('|') };
    }
    return { clangMs, headerMs, hostMs, linkMs, ...probeHttp(cwd, exe, edited) };
}

function probeHttp(cwd, exe, edited) {
    let runMs = 0;
    const result = [65535, 65536, 65537].map(size => {
        const head = 'POST /echo HTTP/1.1\r\nHost: x\r\nContent-Length: ' + size + '\r\n\r\n';
        const proc = run(cwd, exe, [head], size > (edited ? 65535 : 65536) ? 4 : 0);
        runMs += proc.ms;
        return proc.exit;
    });
    return { runMs, result: result.join('|') };
}

// 每轮首个请求从启动进程前计时，后续从发送 build 起算。都计入接收、解码整份 C 的时间。
function resident(cwd, args) {
    let child, lines, closed, failure;
    let stderr = '';
    async function build(dest) {
        const start = performance.now();
        if (!child) {
            child = spawn(compiler, ['--incremental', ...args], { cwd, ...options });
            closed = new Promise(resolve => child.once('close', resolve));
            child.on('error', err => { failure = err; });
            child.stdin.on('error', err => { failure = err; });
            child.stderr.setEncoding('utf8').on('data', text => { stderr += text; });
            lines = createInterface({ input: child.stdout, crlfDelay: Infinity })[Symbol.asyncIterator]();
        }
        child.stdin.write(dest ? `build ${dest}\n` : 'build\n');
        const line = await lines.next();
        if (line.done) throw failure ?? Error('常驻进程提前结束 ' + stderr);
        const { ok, error, code, warnings, output, nativeHit, hit, parsedFiles, reusedFiles, loweredFunctions, reusedFunctions }
            = JSON.parse(line.value);
        assert.equal(ok, true, error);
        const bytes = Buffer.from(code);
        const ms = performance.now() - start;
        assert.deepEqual(warnings, []);
        assert.equal(output, dest ?? null);
        assert.equal(nativeHit, !!dest && hit);
        return { ms, bytes, nativeHit, stats: { hit, parsedFiles, reusedFiles, loweredFunctions, reusedFunctions } };
    }
    async function close() {
        if (!child) return;
        if (child.stdin.writable && child.exitCode === null && child.signalCode === null)
            child.stdin.end('quit\n');
        const status = await closed;
        if (status !== 0) throw Error('常驻进程退出 ' + (status ?? child.signalCode) + ' ' + stderr);
        if (failure) throw failure;
        assert.equal(stderr, '');
    }
    return { build, close };
}

function checkReuse(sample, phase, stats, reference) {
    const { hit, parsedFiles, reusedFiles, loweredFunctions, reusedFunctions } = stats;
    const first = phase === 'before';
    const unchanged = phase === 'same' || phase === 'sameEdit';
    assert.equal(hit, unchanged);
    assert.equal(parsedFiles, first ? sample.files : unchanged ? 0 : 1);
    assert.equal(reusedFiles, sample.files - parsedFiles);
    reference.functions ??= loweredFunctions;
    assert.equal(loweredFunctions + reusedFunctions, reference.functions);
    if (first) assert.equal(reusedFunctions, 0);
    else assert(reusedFunctions > 0, '未复用函数');
    if (unchanged) assert.equal(loweredFunctions, 0);
    else assert(loweredFunctions > 0, '应重新生成改动的函数');
}

async function measure(sample, round, src, original, reference) {
    const session = resident(src, sample.args);
    const rows = [];
    try {
        for (const phase of phases) {
            const edited = phase === 'edit' || phase === 'sameEdit';
            if (phase === 'edit' || phase === 'restore') {
                const text = edited ? original.replace(sample.from, sample.to) : original;
                fs.writeFileSync(join(src, sample.module), text);
            }
            // 每次全量对照都只复制当前输入，空目录中没有旧版对象文件或缓存。
            const clean = join(out, sample.name, round + '-' + phase, 'src');
            fs.cpSync(src, clean, { recursive: true });
            const once = () => run(clean, compiler, sample.args);
            // 轮换两种生成顺序，减少总是由一方先读源码或启动编译器的偏差。
            const full = round % 2 ? once() : null;
            const dest = values.native ? join(clean, '..', 'incremental.exe') : undefined;
            const inc = await session.build(dest);
            const control = full ?? once();
            assert.equal(control.stderr.length, 0, control.stderr.toString());
            checkReuse(sample, phase, inc.stats, reference);
            if (values.native) {
                assert.equal(inc.bytes.length + control.stdout.length, 0);
                // 发布的 EXE 各自运行。PE 的链接时间戳不要求相等。
                const a = probeHttp(clean, dest, edited);
                const b = probeHttp(clean, join(clean, 'full.exe'), edited);
                assert.equal(a.result, b.result);
                rows.push({
                    project: sample.name, round, phase, fullMs: control.ms, incrementalMs: inc.ms,
                    ...inc.stats, nativeHit: inc.nativeHit, result: a.result
                });
                continue;
            }
            assert(inc.bytes.equals(control.stdout), clean + ' 常驻与全量的 C 输出字节不同');
            const key = edited ? 'changed' : 'original';
            reference[key] ??= inc.bytes;
            assert(inc.bytes.equals(reference[key]), clean + ' 相同源码生成的 C 不一致');
            if (edited) assert(!inc.bytes.equals(reference.original), '改动没有反映到 C 输出');
            rows.push({
                project: sample.name, round, phase, fullMs: control.ms, incrementalMs: inc.ms,
                ...inc.stats, ...native(clean, sample, edited, inc.bytes, reference),
                cBytes: inc.bytes.length, cSHA256: hash(inc.bytes)
            });
        }
    } finally {
        await session.close();
    }
    return rows;
}

function median(xs) {
    xs.sort((a, b) => a - b);
    return (xs[Math.floor((xs.length - 1) / 2)] + xs[Math.floor(xs.length / 2)]) / 2;
}

async function main() {
    if (values.native) {
        cases.splice(1); // live-synth 使用库接口，不能从 engine.ac 独立构建应用。
        cases[0].args = ['--allow', 'IO', '--build', 'full.exe', 'route.ac'];
    }
    const report = {
        compiler, compilerSHA256: hash(fs.readFileSync(compiler)), cpu: os.cpus()[0]?.model,
        node: process.version, lean, clang: run(process.cwd(), clang, ['--version']).stdout.toString().trim(),
        flags, rounds, projects, cases, medianMs: {}
    };
    const rows = [];
    for (const sample of cases) {
        const root = join(projects, sample.batch);
        const src = join(out, sample.name, 'src');
        fs.mkdirSync(src, { recursive: true });
        const project = join(root, sample.name, 'src');
        for (const file of fs.readdirSync(project)) {
            if (file.endsWith('.ac')) fs.copyFileSync(join(project, file), join(src, file));
        }
        const helper = sample.name === 'mini-http' ? 'route.ac' : 'key.c';
        fs.copyFileSync(join(root, 'bench', helper), join(src, helper));
        const original = fs.readFileSync(join(src, sample.module), 'utf8');
        assert.equal(original.split(sample.from).length, 2, '需要唯一改动位置 ' + sample.from);
        const reference = {};
        for (let round = 0; round <= rounds; ++round) {
            console.log(sample.name, round);
            rows.push(...await measure(sample, round, src, original, reference));
        }
        const table = report.medianMs[sample.name] = {};
        for (const phase of phases) {
            const group = rows.filter(r => r.project === sample.name && r.round && r.phase === phase);
            const metrics = Object.keys(group[0]).filter(k => k.endsWith('Ms') && group[0][k] !== undefined);
            table[phase] = Object.fromEntries(metrics.map(k => [k, median(group.map(row => row[k]))]));
        }
        console.table(table);
    }
    assert.equal(hash(fs.readFileSync(compiler)), report.compilerSHA256, '编译器在测量期间发生变化');
    const columns = Object.keys(rows[0]);
    const csv = rows.map(row => columns.map(k => row[k]).join(','));
    fs.writeFileSync(join(out, 'samples.csv'), [columns.join(','), ...csv].join('\n') + '\n');
    fs.writeFileSync(join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
}
main().catch(err => { console.error(err); process.exitCode = 1; });
