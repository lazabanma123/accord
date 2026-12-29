// 2048 * 32768 updates. Expected checksum: 69204992.
// Define CHECKED to retain the per-element and checksum overflow tests.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    const size_t size = 2048;
    size_t *xs = malloc(size * sizeof *xs);
    if (!xs) return 1;
    for (size_t i = 0; i < size; ++i) xs[i] = i;

    for (int pass = 0; pass < 32768; ++pass) {
        for (size_t i = 0; i < size; ++i) {
#ifdef CHECKED
            if (xs[i] == SIZE_MAX) goto overflow;
#endif
            xs[i] += 1;
        }
    }
    size_t sum = 0;
    for (size_t i = 0; i < size; ++i) {
#ifdef CHECKED
        if (sum > SIZE_MAX - xs[i]) goto overflow;
#endif
        sum += xs[i];
    }
    free(xs);
    printf("%zu\n", sum);
    return 0;
#ifdef CHECKED
overflow:
    free(xs);
    fputs("OVERFLOW\n", stderr);
    return 1;
#endif
}
