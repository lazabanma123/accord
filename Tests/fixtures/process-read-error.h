/* Compiled only into the test copy. Keep the real file and its first five
   reads. Distinct markers prove that the fault fired and fclose succeeded. */
#include <stdio.h>
#include <stdlib.h>

static FILE *observed_file;
static unsigned observed_reads;
static int closed;

/* A short block may contain a valid prefix and report a read error together. */
static size_t observed_read(void *ptr, size_t size, size_t count, FILE *file) {
    if (!observed_file) observed_file = file;
    if (closed || file != observed_file || size != 1) abort();
    unsigned char *bytes = ptr;
    size_t n = 0;
    while (n < count) {
        if (++observed_reads == 6) {
            fputc('!', stderr);
            break;
        }
        int c = fgetc(file);
        if (c == EOF) break;
        bytes[n++] = (unsigned char)c;
    }
    return n;
}

static int observed_getc(FILE *file) {
    unsigned char byte;
    return observed_read(&byte, 1, 1, file) ? byte : EOF;
}

static int observed_error(FILE *file) {
    if (observed_reads == 6 && file == observed_file) return 1;
    return ferror(file);
}

static int observed_close(FILE *file) {
    if (closed || !file || file != observed_file) abort();
    closed = 1;
    observed_file = NULL;
    int rc = fclose(file);
    if (rc == 0) fputc('C', stderr);
    return rc;
}

#undef fread
#undef fgetc
#undef ferror
#undef fclose
#define fread observed_read
#define fgetc observed_getc
#define ferror observed_error
#define fclose observed_close
