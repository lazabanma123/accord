'use strict';

// 读取 G4Batch4 总控生成的可信副本。独立编译插桩版，不参与正式计时。
// 在 x64 Developer PowerShell 里设置 $env:LEAN_ROOT = (& lean --print-prefix)。
const fs = require('node:fs');
const { join, resolve } = require('node:path');
const assert = require('node:assert/strict');
if (process.argv.length !== 4 || !process.env.LEAN_ROOT)
    throw Error('node bench/CheckVectorSpace.cjs <G4Batch4 输出> <新目录>，需要 LEAN_ROOT');
const root = resolve(process.argv[2]);
const dest = resolve(process.argv[3]);
const { evidence } = require(join(root, 'evidence.cjs'));
fs.mkdirSync(dest);

// 在最后一次写入前核对堆审计表。只读已经完成分配的元数据，不读未写入的内容。
const needle = 'return (unsigned char *)p->items + p->length++ * p->dense_stride;';
const probe = String.raw`
    if (p->length + 1 >= 100000 && p->length + 1 == p->value.bits / stride) {
        bench_lock();
        size_t i = bench_find(p->items);
        if (!bench_table[i].ptr || p->capacity != p->length + 1 ||
            p->dense_stride != stride || bench_table[i].size != p->capacity * p->dense_stride)
            bench_invalid("vector capacity");
        fprintf(stderr, "DENSE %zu %zu %zu\n", p->capacity, p->dense_stride, bench_table[i].size);
        bench_unlock();
    }
`;

const report = {};
for (const project of ['tiny-renderer', 'parallel-raytracer']) {
    const source = join(root, project);
    const { file, run, build } = evidence(join(dest, project));
    const original = fs.readFileSync(join(source, 'plain.c'), 'utf8');
    assert.equal(original.split(needle).length, 2, '需要唯一的连续向量写入测点');
    fs.copyFileSync(join(root, 'probe/HeapAudit.h'), file('HeapAudit.h'));
    fs.writeFileSync(file('vectors.c'), '#include "HeapAudit.h"\n#define main measured_main\n' +
        original.replace(needle, probe + needle) +
        '\n#undef main\nint main(int n, char **a) { bench_begin(); return measured_main(n, a); }\n');
    build('vectors');
    const scene = project === 'tiny-renderer';
    for (const name of scene ? ['scene'] : ['soft1', 'soft8']) {
        const work = file(name);
        fs.mkdirSync(work);
        if (scene) fs.copyFileSync(join(source, 'gem.obj'), join(work, 'gem.obj'));
        const bmp = scene ? 'scene.bmp' : 'raytrace.bmp';
        const args = scene ? ['gem.obj', bmp, '1'] : ['37', 'soft', name.slice(-1), 'full'];
        const { err } = run(name, file('vectors.exe'), args, 0, work);
        assert.match(err, /^HEAP alloc=(\d+) grow=\d+ free=\1 peak=\d+ live=0 bytes=0\r?$/m);
        assert.ok(fs.readFileSync(join(work, bmp)).equals(fs.readFileSync(join(source, 'run', name+'-1', bmp))));
        const vectors = [...err.matchAll(/^DENSE (\d+) (\d+) (\d+)\r?$/gm)]
            .map(([, n, w, bytes]) => ({ length: +n, stride: +w, bytes: +bytes }));
        const expected = scene ? [[2457600,24],[2457600,8],[614400,24],[1843254,1]] :
            name === 'soft1' ? [[1440000,1]] : Array.from({length:8}, (_,i) => [9600*(i<6?19:18),1]);
        assert.deepEqual(vectors.map(v => [v.length, v.stride]).sort(), expected.sort());
        const total = vectors.reduce((n, v) => n + v.bytes, 0);
        assert.equal(total, expected.reduce((n,[count,width]) => n + count * width, 0));
        report[name] = { total, vectors };
        console.log(name, vectors.length, 'vectors,', total, 'bytes');
    }
}
fs.writeFileSync(join(dest, 'report.json'), JSON.stringify(report, null, 2) + '\n');
