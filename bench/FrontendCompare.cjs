#!/usr/bin/env node
'use strict';

// 在仓库根目录运行。计入进程启动和管道输出，不计散列、统计或 Clang。
const { spawnSync } = require('node:child_process');
const { createHash } = require('node:crypto');
const { readFileSync } = require('node:fs');
const { resolve } = require('node:path');

const [before, after, count = '10', ...extra] = process.argv.slice(2);
const rounds = Number(count);
if (!before || !after || extra.length || !Number.isInteger(rounds) || rounds < 1 || rounds > 99) {
    throw Error('node bench/FrontendCompare.cjs BEFORE AFTER [1..99]');
}
const binaries = { before: resolve(before), after: resolve(after) };
const hash = data => createHash('sha256').update(data).digest('hex');
const fingerprints = () => [binaries.before, binaries.after].map(file => hash(readFileSync(file)));
const initial = fingerprints();
const median = xs => {
    const sorted = xs.toSorted((a, b) => a - b);
    return (sorted[(rounds - 1) >> 1] + sorted[rounds >> 1]) / 2;
};

function compare(source, mode) {
    const args = ['--l2-steps', '1000000', mode, source];
    const samples = { before: [], after: [] };
    let reference;
    // 第 0 轮预热，每轮交换两版的执行顺序。每次都比较两个输出流。
    for (let i = 0; i <= rounds; i++) {
        for (const key of i % 2 ? ['after', 'before'] : ['before', 'after']) {
            const start = process.hrtime.bigint();
            const p = spawnSync(binaries[key], args, { timeout: 60000, maxBuffer: 16 * 1024 * 1024 });
            const ms = Number(process.hrtime.bigint() - start) / 1e6;
            if (p.error) throw p.error;
            if (p.status !== 0 || !p.stdout.length) {
                throw Error(`${source} ${mode} ${key} exit=${p.status} ${p.stderr}`);
            }
            const digest = hash(p.stdout) + '/' + hash(p.stderr);
            reference ??= digest;
            if (reference !== digest) throw Error(`${source} ${mode} ${key} round=${i} 输出变化`);
            if (i > 0) samples[key].push(ms);
        }
    }
    return { source, mode, digest: reference, beforeMs: median(samples.before),
        afterMs: median(samples.after), samples };
}

const results = [];
for (const file of ['Tests/fixtures/iter-control.ac', 'examples/type-flow.ac',
    'examples/godhood.ac', 'bench/Cells.ac']) {
    for (const mode of ['--check', '--emit-c']) results.push(compare(file, mode));
}
if (fingerprints().some((value, i) => value !== initial[i])) throw Error('测量期间编译器发生变化');
console.log(JSON.stringify({ platform: process.platform, arch: process.arch, node: process.version,
    rounds, beforeSHA256: initial[0], afterSHA256: initial[1], results }, null, 2));
