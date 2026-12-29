/* Compiled only into the test copy. Keep the real file and its first five
   reads. Distinct markers prove that the fault fired and fclose succeeded. */
#include <stdio.h>
#include <stdlib.h>

static FILE *observed_file;
static unsigned observed_reads;
static int closed;

static int observed_getc(FILE *file) {
    if (!observed_file) observed_file = file;
    if (closed || file != observed_file) abort();
    if (++observed_reads == 6) {
        fputc('!', stderr);
        return EOF;
    }
    return fgetc(file);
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

#undef fgetc
#undef ferror
#undef fclose
#define fgetc observed_getc
#define ferror observed_error
#define fclose observed_close
