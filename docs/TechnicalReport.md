# Accord v2 & SHITalgebra

**Static Resource Safety, Library-Level Paradigms, and Proof-Guided C11 Optimization**

**Report version:** 0.2.0 (2026-12-30)\
**Example syntax:** Accord v2 at `9b7d30e` (2026-12-30)\
**Author:** lazabanma\
**Assisted by:** Gemini Neon, GPT Astra\
**License:** BSD-3-Clause ([LICENSE](../LICENSE))\
**Language:** English (Master) · [中文版](TechnicalReport.zh.md)

> **Version note**　Module names and reproduction commands below refer to `9b7d30e`. Several extensions have since moved to `accord-boost`. See the [import migration table](../stdlib/README.md#外部扩展). The current benchmark uses `derive` in place of `godhood`.

---

## Summary

**Accord v2** is an experimental systems programming language implemented in Lean 4 (`v4.36.0`). The compiler checks ownership before execution and inserts cleanup at scope exits. A move invalidates the old binding. The checker rejects later uses of that binding even in unreachable branches, but permits a fresh binding with the same name. Supported programs can run in the Lean reference interpreter or be translated to C11 and compiled with Clang. Section 4 describes how each path handles external calls.

```accord
fn add = x: i32 -> y: i32 -> i32 {
    x + y
}

fn main = () -> i32 {
    let a = heap.new(7);
    let b = a;
    b.write(add(b.read(), 35));
    b.read()
}
```

In [move.ac](../examples/move.ac), `let b = a` transfers ownership of the same allocation to `b`. The nested call reads 7, adds 35, and writes 42 back. The final `b.read()` returns 42 before scope exit releases the allocation. The [negative example](../examples/invalid/moved.ac) contains a read of `a` inside `if false`. The checker rejects it with `MOVED`.

Three ideas define this release:

1. **A Lean-verified resource model (`SHITalgebra`).** The core resource model lives in a standalone Lean 4 library—**SHITalgebra** (*Scoped Handoff and Invariant Transformation Algebra*)—spanning **260 modules** and **8,923 theorem declarations** (including Lean-generated entries) with **zero `sorryAx`** and only Lean's three standard axioms. It proves prefix resource safety and exit closure for the `E` model, rule irredundance in the fixed whole-slot straight-line model, an exact worst-case lookup bound ($\Theta(m^2)$) for the unindexed functional name environment, and exact output equality (`lower_eq`) for an indexed checker that runs **19.1× faster** on long move chains (`n = 256`).
2. **A small core language with library-level paradigms and runtimes.** Accord keeps a minimal static core and implements OOP forwarding (`std.lang.oop`), contract macros (emitting conditions checked by LIR), reference-counted pools (`std.runtime.rc`), tracing GC (`std.runtime.tracing`), and a restricted module-level `i32` GC rewrite (`std.forbidden.gc` / [`summon_garbage_collector!()`](https://github.com/lazabanma123/accord/blob/9b7d30ef8e8eaa1dadf4158ba96487bd7f001f92/examples/godhood.ac), which collects once with the returned value as root) in `stdlib/`. Expanded code still goes through the same static checker.
3. **Proof-guided C11 optimizations without relaxing language semantics.** Lean proves local properties of the optimizations under explicit assumptions, while differential tests exercise the loop recognizers and generated C. Under Clang `-O2` on archived self-contained microbenchmarks, Accord reaches **`40.05 ms` vs. `40.36 ms`** for hand-written C on `Cells` (12,288 passes, 30 interleaved rounds) and **`98.95 ms`** on 1.07 billion checked integer updates by processing eight elements per vectorized loop iteration (vs. `218.41 ms` for overflow-checked C and `120.86 ms` for unchecked C).

Section 7 states clearly what Lean proves today and what is checked by differential tests and auditing instead.

---

## 1. Why Build Accord This Way?

Three trade-offs shaped Accord’s design.

- **Automation and proof effort.** Interactive proofs can establish detailed properties of concurrent data structures. For routine builds, we want the compiler to check resource safety automatically.
- **A small core and usable abstractions.** Putting each programming paradigm in the compiler adds rules to maintain. Library macros can keep the core small if their output remains readable and subject to static checks.
- **Safety and generated code.** Overflow checks, bounds checks, and NaN handling give programs predictable behavior in the cases they cover. Repeating them inside a hot loop can inhibit vectorization.

Accord addresses these trade-offs in four ways.

1. **Keep the core small.** Core constructs include `let`, `fn`, `struct`/`enum`, `interface`/`impl`, lexical scopes, structured control flow (`if`/`while`/`match`), and automatic cleanup.
2. **Share one lowering pass.** Computation (**CIR**), resource checking (**RIR**), and scalar contracts (**LIR**) use [the same binding, transfer, and cleanup decisions](architecture/README.md). Resource checks involve `Accord/IR/Lower.lean`, `Accord/IR/Flow.lean`, and `E`.
3. **Build abstractions in `stdlib/`.** Compile-time L2 functions support quotation, reflection, and declaration and module macros. [Library examples](https://github.com/lazabanma123/accord/blob/9b7d30ef8e8eaa1dadf4158ba96487bd7f001f92/examples/README.md) include OOP delegation, contract macros, `std.runtime.rc`, and `std.runtime.tracing`. The reference-counted pool stores `i32` payloads. In [the handle-return example](https://github.com/lazabanma123/accord/blob/9b7d30ef8e8eaa1dadf4158ba96487bd7f001f92/examples/rc-return.ac), `Option(Strong) parent!(pool)` identifies the issuing pool for a returned strong handle. At scope exit, the [implementation of `Release` for `Strong`](https://github.com/lazabanma123/accord/blob/9b7d30ef8e8eaa1dadf4158ba96487bd7f001f92/stdlib/runtime/rc.ac) returns the handle to that pool. Expanded code undergoes static checking.
4. **Use local proofs to guide optimization.** The backend selects fast paths based on static analysis or entry guards. If the guard for a growth loop fails, the program runs the original checked loop.

---

## 2. What Is in the Repository

One Lake project ([lakefile.toml](../lakefile.toml)) builds two Lean 4 libraries:

| Part | Path | What it does |
| --- | --- | --- |
| **Resource algebra & proofs** | `SHITalgebra/` (`SHITalgebra.lean`) | Standalone resource model, checker `E`, algebraic properties, cost bounds, and counterexamples (`Core/`, `Derived/`, `Examples/`). Can be imported on its own (`import SHITalgebra`). |
| **Language & compiler** | `Accord/` (`Accord.lean`, `Main.lean`) | Parser, type flow, macro expander (`Frontend/`), IR and checkers (`IR/`), reference interpreter (`Interpreter/`), soundness bridge proofs (`Proof/`), local optimization lemmas (`Optimization/`), and C11 backend (`Backend/C11/`). |
| **Standard library** | [`stdlib/`](../stdlib/README.md) | `collections.vec`, `memory.owned`, `runtime.rc`, `runtime.tracing`, `runtime.identity`, `numeric.math`, `numeric.float`, `platform.io`, `platform.process`, `concurrency.task`, `experiments.concurrency.par`, `lang.oop`, `lang.di`, `experiments.lang.lift`, `forbidden.gc`, and platform hosts. |
| **Examples & tests** | `examples/`, `Tests/` | Runnable positive/negative `.ac` programs, Lean regression suites (`Tests.lean`), and standalone check scripts (`Tests/Checks/`). |
| **Benchmarks & raw CSVs** | `bench/`, `bench/results/` | Self-contained checker and C11 benchmark scripts plus archived raw measurement CSVs. |

---

## 3. What `SHITalgebra` Proves in Lean 4

**SHITalgebra** (*Scoped Handoff and Invariant Transformation Algebra*) models slot ownership, move invalidation, shared/exclusive borrowing, allocator parent-child dependencies, control-flow joins and loops, parallel read/write conflict admission, and host capability permissions.

The [axiom audit](theory/reference/AuditAxioms.lean) examines every declaration originating in the **260 modules** of `SHITalgebra` and `SHITalgebra.Examples`. It counts **19,901 declarations**, including **8,923 theorem entries** with Lean-generated declarations included. Their combined dependencies contain only `propext`, `Classical.choice`, and `Quot.sound`. The audit fails on any other axiom, including `sorryAx`. It separately reports the same three axioms for `Accord.Acceptance.runSource_safe` and `Accord.Acceptance.runSource_error_safe`. [Replay.lean](theory/reference/Replay.lean) checks selected theorems and evaluations. Section 6 gives both commands.

### 3.1 Plain-English Map of Key Theorems

| Question | Lean Module(s) | Key Theorems | What Is Proved |
| --- | --- | --- | --- |
| Does the slot table agree with the reference heap? | `SHITalgebra/Core/Base/{Model,Soundness}.lean` | `project`, `simulation`, `check_iff_runs` | Starting from empty states, the table check succeeds exactly when reference heap execution succeeds. For an initial heap `h` satisfying `NoFuture h`, simulation starts from `project h`. |
| Why can't you read an old binding after moving it? | `SHITalgebra/Core/Owner/Owner.lean` | `move_iff`, `old_name_rejected`, `relay_move` | Moving invalidates the old binding for subsequent operations (`read`, `write`, `move`, `free`), while rebinding the same name to a new resource remains valid. |
| What does passing `E.check` guarantee? | `SHITalgebra/Core/E/Check.lean` | `E.safe_prefix`, `E.closed`, `E.core_iff`, `E.block_iff` | Every finite prefix of execution stays resource-safe, and normal exit leaves zero live slots. For straight-line whole-slot blocks, passing `E.check` is both necessary and sufficient for safe closed execution. |
| When does replacing a fragment preserve admission? | `SHITalgebra/Derived/Algebra/{CheckEquivalence,ParallelAdmission,ScopeExit}.lean` | `SameCheck.iff_at`, `SameCheck.loop`, `Parallel.footprint_iff`, `SameAdmission.parallel` | `SameCheck` preserves verdicts in sequential, branching, and loop contexts. For a parallel block with fixed surrounding code, it suffices to preserve each arm’s `touch` and `writes` sets and to satisfy `Shuffle` for both the original and replacement interleavings. This conclusion concerns admission only. |
| Are the eight core whole-slot rules necessary? | `SHITalgebra/Derived/Algebra/Irredundance.lean` | `sound_iff`, `SlotCheck.closed_iff`, `SlotCheck.prefix_differs` | Each of the eight checks is necessary for soundness in the fixed name-environment model (`put`, `transfer`, straight-line whole-slot blocks). With a live-slot table and a closed-exit requirement, omitting the creation-time slot check preserves final acceptance but changes prefix acceptance. |
| When do branches and loops pass directly or after normalization? | `SHITalgebra/Derived/Algebra/{PathComplete,DelayJoin,LoopBoundary}.lean` | `SHITalgebra.E.Paths` · `direct_iff`, `normalize_iff`, `certified`, `single_round` | Direct acceptance of `p` is equivalent to `Closed p ∧ Joins true Frame.start p`. Acceptance of `normalize p` is equivalent to `Closed p ∧ Joins false Frame.start p`. Under the latter condition, `certified` also matches complete instruction sequences to the original paths. `single_round` gives a necessary frame-restoration condition for a loop back edge. |
| How many lookup steps can unindexed name resolution take? | `SHITalgebra/Derived/Algebra/CheckCost.lean` | `upper`, `accepted_upper`, `tight_all`, `tight_accepted` | For an $m$-instruction block, the unindexed lookup cost peaks at $m(m-1)$ for arbitrary blocks ($m \ge 1$) and $(m-1)^2$ for accepted blocks ($m \ge 2$), with matching examples reaching a peak history depth of $m$. |
| Does the faster indexed checker match the spec? | `SHITalgebra/Core/Owner/Owner.lean` | `Owner.Indexed.lower`, `lower_eq` | Yes: the segment-indexed lookup returns the exact same value as the reference functional version on every input (speedup is established empirically). |
| How does checked Accord source connect to `E`? | `Accord/Proof/Acceptance.lean` | `executeCode_safe`, `interpret_safe`, `runSource_safe` | On successful execution of `main` in the reference interpreter, the whole-slot replay of that frame's executed path (recording call handoffs without inlining callee internals, and allowing fresh creation slot IDs) passes `E.check` and is closed. |
| What if interpretation stops halfway (OOM / out of fuel)? | `Accord/Proof/PrefixSafety.lean` | `Drive.Failure.unique`, `runSource_error_safe` | Separates static rejection, mid-frame interruption, and post-frame entry failure. If execution stops inside the frame, the completed-operation sequence is unique and every prefix of its whole-slot replay satisfies `Owner.SafeRun`, although some resources may still be live. |

For a full question-by-question index of all modules and counterexamples, see [docs/theory/Guide.md](theory/Guide.md).

---

## 4. Proof-Guided Optimization and the C11 Backend

The [C11 backend](../Accord/Backend/C11.lean) emits standalone C11 for supported computations and local resources. Native builds use `--host` to bind user-supplied C adapters. The reference interpreter uses a declared `mock` for external calls and reports `UNBOUND_FFI` if the call has no simulation model. The [input example](../examples/ffi-generated.ac) returns `42` under interpretation. Native tasks require platform thread support.

Early benchmarks showed that naive C11 output paid heavy overhead from generic boxed values (`ac_value`), repeated buffer-header checks inside loops, atomic reference-count traffic across threads, and per-operation overflow/NaN checks that prevented Clang from vectorizing loops.

The [optimization modules](../Accord/Optimization/) pair local mathematical lemmas with implementations that recognize and rewrite code. The table distinguishes the assumptions of the proofs from the transformations exercised by differential tests.

| Optimization Area | Lean Module(s) | Key Local Lemmas & Explicit Scope | What It Saves at Runtime |
| --- | --- | --- | --- |
| **Stack-frame compaction & transfer pruning** | `C11Frames.lean`, `C11Transfer.lean`, `C11Snapshot.lean` | `selfStore_eq`, `schedule_safe`, `schedule_eq`, `read_pack` | Compresses stack frames (`Frames.compact` is tested differentially; `C11Transfer` lemmas cover local self-stores and transfer schedules), removes redundant retain/release pairs, and packs scalar snapshots. |
| **Buffer access fusion & dense loop views** | `C11BufferAccess.lean`, `C11DenseLayout.lean`, `C11LoopView.lean` | `fuse_eq`, `certified_path`, `lookup_eq`, `reuse_eq` | Checks a dense vector's stride and header once before a loop instead of on every element access. |
| **Bounds & return-slot localization** | `C11Bound.lean`, `C11LoopBound.lean`, `C11ResultSlot.lean` | `eligible_access`, `certified_dispatch`, `exactly_once`, `output_eq` | Removes per-element index checks inside recognized scan bounds and keeps composite return slots local in hot loops. |
| **Entry-guarded linear growth** | `C11Growth.lean`, `C11LoopGrowth.lean` | `run_covered`, `dispatch_eq`, `checked_eq`, `rounds_le`, `Budget.guard_eq` | Over natural numbers with fixed non-negative increment $\delta$ and at most $n$ updates per element, `C11Growth` proves that checking $x + n\delta \le \mathrm{MAX}$ once on entry guarantees no inner overflow (falling back to the original checked loop on failure to preserve error ordering). Loop recognition and rewriting in `C11LoopGrowth` are exercised by differential tests. |
| **Integer intervals, float ranges & counters** | `C11Interval.lean`, `C11RecordRange.lean`, `C11FloatRange.lean`, `C11Counter.lean`, `C11CheckedAdd.lean`, `C11SignedDiv.lean` | `bounds_sound`, `initial`, `advance`, `canonical_eq`, `checkedI64_eq`, `add_safe`, `signed_eq` | Tracks integer intervals across struct updates and loop counters; removes redundant NaN canonicalization and `f64 → i64` range checks under explicit rounding assumptions (`C11FloatRange.lean`). |

---

## 5. Historical Benchmark Results

The timing and working-set summaries below use archived data in [`bench/results/`](../bench/results/). Measurements were taken on **Windows x64 (AMD Ryzen 9 9950X)** using Lean 4.36.0, Clang 23.1.1 (`-std=c11 -O2`), and LLD. Times are medians of timed rounds after warmup. The [benchmark guide](../bench/README.md) identifies the development revisions used for historical comparisons. The instruction counts in §5.2 come from inspecting generated assembly.

### 5.1 Checker Scaling via Indexed Name Lookup (`bench/results/71-names.csv`)

Measured via `lake exe checkNames` (median nanoseconds per block across 5 timed runs). Here $n$ is the number of moves (`move` blocks contain $n + 2$ instructions; `leak` blocks contain $n + 1$ instructions). In `SHITalgebra/Core/Owner/Owner.lean`, short blocks of length $\le 8$ continue to use the unindexed path.

| Case | Moves $n$ | Reference (`original`) | Indexed (`current`, output-equal via `lower_eq`) | Speedup |
| --- | ---: | ---: | ---: | ---: |
| `move` (single-resource handoff chain) | 16 | 5,457 ns | 2,553 ns | 2.14× |
| `move` | 64 | 70,004 ns | 11,225 ns | 6.24× |
| `move` | 128 | 272,328 ns | 24,693 ns | 11.03× |
| `move` | 256 | 1,066,775 ns | **55,843 ns** | **19.10×** |
| `leak` (rejected unclosed chain) | 256 | 1,159,612 ns | **55,793 ns** | **20.78×** |

The near-linear trend is specific to these single-resource chains. In the `grow` workload, where $n$ counts live bindings at the peak, doubling $n$ from 128 to 256 increased the indexed checker’s time from `287,162 ns` to `1,173,325 ns`.

### 5.2 Native C11 Microbenchmarks vs. Hand-Written C

#### A. Integer Scan (`bench/IntegerScan.ac` vs. `bench/IntegerScan.c`, 2,048 × 524,288 ≈ 1.07 billion updates)

- **Step 1 — Return-slot localization (`bench/results/78-long.csv`, dev `90118fc → d741d88`, 16 interleaved rounds, checksum `1075837952`):**
  - Accord before: `1970.98 ms`
  - Accord after: **`218.89 ms`** (**9.00× faster**, within **0.8%** of overflow-checked hand-written C at `217.16 ms`)
  - Hand-written C (unchecked): `119.76 ms`
- **Step 2 — Entry-guarded linear growth (`bench/results/79-long.csv`, dev `d741d88 → 88b613b`, 24 interleaved rounds):**

| Variant (`79-long.csv`) | Median Wall Time | Peak Working Set | Checksum |
| --- | ---: | ---: | ---: |
| Accord (`before`: `d741d88`) | 220.36 ms | ~4.4 MiB | `1075837952` |
| **Accord (`after`: `88b613b`, entry-guarded fast path)** | **98.95 ms** | ~4.4 MiB | `1075837952` |
| Hand-written C (`checked`, `-DCHECKED`) | 218.41 ms | ~4.4 MiB | `1075837952` |
| Hand-written C (`hand`, unchecked) | 120.86 ms | ~4.4 MiB | `1075837952` |

In the archived build, the inner loop processed **eight elements per vectorized iteration** using four `psubq` instructions. The new Accord build ran `2.23×` faster than the previous one. Clang also vectorized the unchecked C baseline. We have not isolated the cause of the gap between `98.95 ms` and `120.86 ms`. If the entry guard fails, execution returns to the original checked loop.

#### B. Mixed Float & 4-Field Struct Loop (`bench/Cells.ac` vs. `bench/Cells.c`, 1,024 × 12,288 updates)

From `bench/results/82-cells.csv` (dev `88b613b → e3548d4`, 30 interleaved rounds, checksum `579154054`):

| Variant (`82-cells.csv`) | Median Wall Time | Checksum |
| --- | ---: | ---: |
| Accord (`before`: `88b613b`) | 47.36 ms | `579154054` |
| **Accord (`after`: `e3548d4`)** | **40.05 ms** | `579154054` |
| Hand-written C (`hand`: `Cells.c`) | 40.36 ms | `579154054` |

Median wall time drops by `15.4%` and sits within **~0.76%** of hand-written C across 30 interleaved rounds (no formal statistical equivalence test was run).

### 5.3 Heap Audit, Multi-Threaded SQL, Incremental Emission, and Larger Apps

- **Zero tracked allocation leaks on exit (`bench/results/57-heap.csv`):** `bench/HeapAudit.h` instruments direct heap calls inside each instrumented C translation unit. Across all 20 rows in `57-heap.csv` (`godhood`, `cells`, `cells-c`, `sql-1`, `sql-8`, `audio`, `scene`, `soft1`, `soft8`, `hard8`, across both versions), every audited run satisfies **`alloc == free`** and passes the audit gate with zero leftover tracked allocations. Compact vector layout reduced peak requested bytes by `6.7×` on software rasterization (`623.0 → 92.6 MiB`), `18.7×` on SQL (`247.7 → 13.3 MiB`), and `81×` on raytracing (`112.0 → 1.38 MiB`).
- **Eight-thread SQL scans.** The two experiments used separate baselines.
  - **Iteration 73 ([`73-samples.csv`](../bench/results/73-samples.csv)).** Reducing atomic reference-count operations on shared records brought the median from **`1141.55 ms` to `413.06 ms`**.
  - **Iteration 74 ([`74-sql.csv`](../bench/results/74-sql.csv)).** After changes to buffer access, internal linkage, and arithmetic helpers, the median fell from **`453.86 ms` to `392.53 ms`**. The [reference-count instrumentation](../bench/SqlTransfers.ps1) runs separately on one thread and is excluded from these timings.
- **Incremental C emission.** After a one-constant edit in `mini-http` and `live-synth`, the resident compiler reused unchanged modules and functions. Median C emission time fell from about `72–74 ms` to `12–13 ms` ([`65-samples.csv`](../bench/results/65-samples.csv)). Compiling the emitted C file with Clang took another `390–640 ms`. A separate end-to-end test of `mini-http` alone measured median time to a new executable after an edit at `543.70 ms` and `496.96 ms` for ordinary and resident builds, respectively ([`65-native.csv`](../bench/results/65-native.csv)).
- **Neutral end-to-end result on three larger external apps (`bench/results/82-builds.csv`, `82-asm.csv`, `82-samples.csv`, `82-repeat.csv`):** Across `mini-sql`, `audio-dsp`, and `parallel-raytracer`, `82-builds.csv` shows 39 fewer checked additions, 1 fewer checked subtraction, and 2 fewer float canonicalizations at static call sites. All **268 runs** across `82-samples.csv` and `82-repeat.csv` (240 timed runs plus 28 validation/warmup runs, including expected failure checks) matched expected outputs, **but no consistent overall runtime speedup was observed on those three applications**. Those external apps and fixtures are not distributed in this repository (see [bench/README.md](../bench/README.md)).

---

## 6. Reproduction Guide

Build and audit the libraries first. Use the native checks to validate the current compiler, and the archived measurements to examine historical performance.

### Prerequisites
- Lean `v4.36.0` via `elan` (pinned in [lean-toolchain](../lean-toolchain))
- Native C11 checks and benchmark scripts target **Windows x64** with **PowerShell 7.4+**, Visual Studio C++ Build Tools, and the Windows SDK inside **x64 Developer PowerShell** (Clang and LLD come with Lean)

### 1. Build the Libraries, Audit Axioms, and Replay Selected Theorems
```sh
lake exe cache get Mathlib.Data.Set.Basic Mathlib.Algebra.GroupWithZero.Defs
lake build
lake build accord checkBench checkNames
lake env lean docs/theory/reference/AuditAxioms.lean
lake env lean docs/theory/reference/Replay.lean
lake exe accord --trace examples/move.ac             # returns 42 and releases one allocation
lake exe accord --check examples/invalid/moved.ac    # fails as expected with MOVED
```

### 2. Verify Native C11 Outputs, Checksums & Self-Contained Benchmarks (Windows x64)
```powershell
lake exe accord --native examples/godhood.ac          # prints 42
lake env lean --run Tests/Checks/CheckProjection.lean
lake env lean --run Tests/Checks/CheckC11.lean
lake env lean --run Tests/Checks/CheckTasks.lean
lake exe checkNames

$cli = (Resolve-Path .lake/build/bin/accord.exe).Path
$out = Join-Path $env:TEMP ("accord-verify-" + [guid]::NewGuid().ToString("N"))
pwsh -NoProfile -File bench/Run.ps1 -OutDir "$out/base" -Rounds 1
if ($LASTEXITCODE) { throw 'Baseline checks failed' }
pwsh -NoProfile -File bench/CellsCompare.ps1 -Before $cli -After $cli -OutDir "$out/cells" -Rounds 1
if ($LASTEXITCODE) { throw 'Cells failed' }
pwsh -NoProfile -File bench/CellsCompare.ps1 -Before $cli -After $cli -OutDir "$out/int" -LongIntegerScan -Rounds 1
if ($LASTEXITCODE) { throw 'IntegerScan failed' }
```

`bench/Run.ps1` runs `godhood`, short `Cells`, and `Cells.c`. Passing `$cli` for both `-Before` and `-After` checks current correctness and checksums (`783446508` for short `Cells`, `579154054` for long `Cells`, and `1075837952` for long `IntegerScan`).

### 3. Recomputing Historical Comparisons
The archived CSV files in `bench/results/` suffice to recompute the medians. To repeat the measurements, obtain the historical compiler revisions separately and use the source files, standard library, and scripts for each revision. The [benchmark guide](../bench/README.md) lists the external applications needed for the larger workloads.

To test an older project with the current compiler, update a copy of its `.ac` and `.ach` files to the [parenthesized call syntax](language/README.md#参数组与调用) and current import paths. Keep the originals for historical runs. Their checksums apply only to the unmodified files.

---

## 7. What Is Proved — and What Is Not

1. **What Lean proves today:**
   - Resource safety, exit closure, lookup complexity bounds, and fixed-model eight-rule irredundance on the formal `E` model (`SHITalgebra`, 260 modules, zero `sorryAx`, standard axioms only).
   - On successful execution of `main` in the reference interpreter, the whole-slot replay of that frame's executed path passes `E.check` and is closed (`Accord/Proof/Acceptance.lean`). If execution stops inside the frame, every prefix of the replay of completed operations satisfies `Owner.SafeRun`, although some resources may still be live (`Accord/Proof/PrefixSafety.lean`).
   - Local mathematical properties of optimization conditions under explicit assumptions (`Accord/Optimization/`).
2. **What Lean does NOT prove yet:**
   - The full path from Accord IR to C11 and machine code remains unverified. This includes the growth-loop recognizer (`C11LoopGrowth.lean`), frame compaction (`C11Frames.lean`), the emitter (`Accord/Backend/C11.lean`), C runtime headers, Clang/LLD, and native thread interleavings. `CheckProjection.lean` checks resource projections. `CheckC11.lean` compares interpreter and native results, `CheckTasks.lean` exercises selected thread behaviors, and `HeapAudit.h` tracks instrumented allocations.
3. **Trusted C host adapters:** Any C file passed to `--host` is trusted code. Permission flags (`--allow IO`, `--allow Thread`, etc.) gate static admission and do not sandbox arbitrary C.
4. **Prototype status:** The standard library, diagnostics, and non-Windows benchmark scripts are still evolving. External multi-file workloads referenced in historical CSVs are kept outside this snapshot and documented in [bench/README.md](../bench/README.md).

---

## 8. License and Citation

Distributed under the **BSD 3-Clause License** ([LICENSE](../LICENSE)). See [CITATION.cff](../CITATION.cff) for machine-readable citation metadata.
