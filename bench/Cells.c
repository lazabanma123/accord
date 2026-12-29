// 1024 × 768 updates. Expected checksum: 783446508.
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    size_t start, stop;
    int64_t num;
    double real;
} Cell;

int main(void) {
    const size_t size = 1024;
    Cell *cells = malloc(size * sizeof *cells);
    if (!cells) return 1;
    for (size_t i = 0; i < size; ++i)
        cells[i] = (Cell){i, i + 1, (int64_t)i, 0.0};

    int64_t total = 0;
    for (int pass = 0; pass < 768; ++pass) {
        for (size_t i = 0; i < size; ++i) {
            Cell c = cells[i];
            int64_t width = (int64_t)(c.stop - c.start);
            double value = c.real * 0.5 + (double)c.num * 0.25;
            int64_t num = (c.num + (int64_t)value + width) % 1009;
            cells[i] = (Cell){c.stop, c.stop + 1 + c.start % 13, num, value};
            total += (int64_t)(value * 4.0);
        }
    }
    free(cells);
    printf("%" PRId64 "\n", total);
    return 0;
}
