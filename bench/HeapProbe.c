#include "HeapAudit.h"
#include <string.h>

/* Default: HEAP alloc=3 grow=2 free=3 peak=60 live=0 bytes=0 */
int main(int argc, char **argv) {
    bench_begin();
    if (argc == 2) {
        if (!strcmp(argv[1], "empty")) return 0;
        if (!strcmp(argv[1], "leak")) return malloc(13) ? 0 : 1;
        if (!strcmp(argv[1], "unknown")) { free(&argc); return 1; }
        if (!strcmp(argv[1], "resize")) { (void)realloc(&argc, 9); return 1; }
        return 2;
    }
    unsigned char *a = malloc(16);
    unsigned char *b = calloc(3, 4);
    unsigned char *c = realloc(NULL, 8);
    if (!a || !b || !c || b[11]) return 1;
    a[0] = 42;
    a = realloc(a, 40);
    c = realloc(c, 2);
    if (!a || !c || a[0] != 42 || bench_stats.bytes != 54 || bench_stats.live != 3) return 1;
    /* A failed resize must leave both the old block and its charge intact. */
    volatile size_t impossible = SIZE_MAX / 4;
    if (realloc(a, impossible) || a[0] != 42 || bench_stats.bytes != 54) return 1;
    free(NULL);
    free(b);
    free(a);
    free(c);
    return bench_stats.alloc == 3 && bench_stats.grow == 2 && bench_stats.freed == 3 &&
           bench_stats.peak == 60 && !bench_stats.live && !bench_stats.bytes ? 0 : 1;
}
