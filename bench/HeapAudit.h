#ifndef ACCORD_BENCH_HEAP_AUDIT_H
#define ACCORD_BENCH_HEAP_AUDIT_H

/* Windows x64 Clang, one translation unit. Call bench_begin once before
   starting workers. Only the four direct C calls below are in scope. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

long _InterlockedCompareExchange(volatile long *, long, long);
long _InterlockedExchange(volatile long *, long);
static volatile long bench_busy;
static inline void bench_lock(void) {
    while (_InterlockedCompareExchange(&bench_busy, 1, 0)) {}
}
static inline void bench_unlock(void) { _InterlockedExchange(&bench_busy, 0); }

/* Keep the table out of the measured heap. At least one slot stays empty. */
enum { BENCH_BITS = 21, BENCH_CAP = 1 << BENCH_BITS, BENCH_MASK = BENCH_CAP - 1 };
typedef struct { void *ptr; size_t size; } bench_block;
static bench_block bench_table[BENCH_CAP];
static struct { size_t alloc, grow, freed, peak, live, bytes; } bench_stats;

static void bench_invalid(const char *reason) {
    fprintf(stderr, "HEAP_INVALID %s\n", reason);
    fflush(stderr);
    _Exit(97);
}

static void bench_report(void) {
    bench_lock();
    fprintf(stderr, "HEAP alloc=%zu grow=%zu free=%zu peak=%zu live=%zu bytes=%zu\n",
            bench_stats.alloc, bench_stats.grow, bench_stats.freed,
            bench_stats.peak, bench_stats.live, bench_stats.bytes);
    if (bench_stats.live || bench_stats.bytes || bench_stats.alloc != bench_stats.freed) {
        fflush(stderr);
        _Exit(97);
    }
    bench_unlock();
}

static inline void bench_begin(void) {
    static int started;
    if (started || atexit(bench_report)) bench_invalid("initialization");
    started = 1;
}

static inline size_t bench_home(void *p) {
    return (((uintptr_t)p >> 3) * UINT64_C(11400714819323198485)) >> (64 - BENCH_BITS);
}

static inline size_t bench_find(void *p) {
    size_t i = bench_home(p);
    while (bench_table[i].ptr && bench_table[i].ptr != p) i = (i + 1) & BENCH_MASK;
    return i;
}

static inline void bench_insert(void *p, size_t size, size_t *counter) {
    if (bench_stats.live >= BENCH_MASK) bench_invalid("table full");
    size_t i = bench_find(p);
    if (bench_table[i].ptr) bench_invalid("duplicate pointer");
    if (*counter == SIZE_MAX || size > SIZE_MAX - bench_stats.bytes) bench_invalid("overflow");
    bench_table[i] = (bench_block){p, size};
    ++*counter;
    ++bench_stats.live;
    bench_stats.bytes += size;
    if (bench_stats.bytes > bench_stats.peak) bench_stats.peak = bench_stats.bytes;
}

/* Shift only entries whose probe sequence crosses the hole. */
static inline void bench_remove(size_t hole) {
    size_t size = bench_table[hole].size;
    if (!bench_stats.live || size > bench_stats.bytes) bench_invalid("underflow");
    --bench_stats.live;
    bench_stats.bytes -= size;
    for (size_t i = (hole + 1) & BENCH_MASK; bench_table[i].ptr; i = (i + 1) & BENCH_MASK) {
        size_t home = bench_home(bench_table[i].ptr);
        if (((hole - home) & BENCH_MASK) < ((i - home) & BENCH_MASK)) {
            bench_table[hole] = bench_table[i];
            hole = i;
        }
    }
    bench_table[hole] = (bench_block){0};
}

/* Serialize the CRT calls as well as the counters so address reuse and
   peak requests have the same order even with several workers. */
static inline void *bench_malloc(size_t size) {
    bench_lock();
    void *p = malloc(size);
    if (p) bench_insert(p, size, &bench_stats.alloc);
    bench_unlock();
    return p;
}

static inline void *bench_calloc(size_t count, size_t size) {
    if (size && count > SIZE_MAX / size) return NULL;
    bench_lock();
    void *p = calloc(count, size);
    if (p) bench_insert(p, count * size, &bench_stats.alloc);
    bench_unlock();
    return p;
}

static inline void bench_free(void *p) {
    if (!p) return;
    bench_lock();
    size_t i = bench_find(p);
    if (!bench_table[i].ptr) bench_invalid("unknown free");
    if (bench_stats.freed >= bench_stats.alloc) bench_invalid("free count");
    bench_remove(i);
    ++bench_stats.freed;
    free(p);
    bench_unlock();
}

static inline void *bench_realloc(void *p, size_t size) {
    /* UCRT releases a non-null block on a zero-size resize. */
    if (p && !size) { bench_free(p); return NULL; }
    bench_lock();
    int resize = p != NULL;
    size_t i = resize ? bench_find(p) : 0;
    if (resize && !bench_table[i].ptr) bench_invalid("unknown realloc");
    void *next = realloc(p, size);
    if (next) {
        if (resize) bench_remove(i);
        bench_insert(next, size, resize ? &bench_stats.grow : &bench_stats.alloc);
    }
    bench_unlock();
    return next;
}

#define malloc(n) bench_malloc(n)
#define calloc(n,s) bench_calloc(n,s)
#define realloc(p,n) bench_realloc(p,n)
#define free(p) bench_free(p)
#endif
