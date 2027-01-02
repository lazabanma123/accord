/* The main thread owns the argument snapshot from init through done.
   Each successful open belongs to one ProcessFile and its scope cleanup. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>

#ifdef _WIN32
#include <corecrt_startup.h>
#include <fcntl.h>
#include <io.h>
#include <share.h>
/* Lean's Clang provides only a partial windows.h. This is the Kernel32 ABI. */
__declspec(dllimport) int __stdcall WideCharToMultiByte(
    unsigned int, unsigned long, const wchar_t *, int, char *, int, const char *, int *);
__declspec(dllimport) int __stdcall MultiByteToWideChar(
    unsigned int, unsigned long, const char *, int, wchar_t *, int);
static const unsigned int ac_process_cp_utf8 = 65001;
__declspec(dllimport) int __stdcall MoveFileExW(const wchar_t *, const wchar_t *, unsigned long);
__declspec(dllimport) unsigned long __stdcall GetFileAttributesW(const wchar_t *);
#else
#include <unistd.h>
#include <sys/stat.h>
/* Strict C11 builds can hide the declaration in stdio.h. */
extern int fileno(FILE *);
#endif

typedef struct {
    char *bytes;
    size_t length;
} ac_process_arg;

static ac_process_arg *ac_process_args;
static int32_t ac_process_count;

static void ac_process_clear_args(void) {
#ifdef _WIN32
    for (int32_t i = 0; i < ac_process_count; ++i) free(ac_process_args[i].bytes);
#endif
    free(ac_process_args);
    ac_process_args = NULL;
    ac_process_count = 0;
}

static int ac_process_done(void) {
    ac_process_clear_args();
    int failed = fflush(stdout) == EOF || ferror(stdout);
    if (fflush(stderr) == EOF || ferror(stderr)) failed = 1;
    return failed;
}

#ifdef _WIN32
static int ac_process_binary(FILE *stream) {
    int fd = _fileno(stream);
    /* Detached programs may lack a standard stream. Reject it on use. */
    return fd < 0 || _setmode(fd, _O_BINARY) != -1;
}

static int ac_process_utf8(ac_process_arg *arg, const wchar_t *path) {
    const unsigned long strict = 0x80; /* WC_ERR_INVALID_CHARS */
    int n = WideCharToMultiByte(ac_process_cp_utf8, strict, path, -1, NULL, 0, NULL, NULL);
    if (!n) return 0;
    char *bytes = malloc((size_t)n);
    if (!bytes) return 0;
    if (WideCharToMultiByte(ac_process_cp_utf8, strict, path, -1, bytes, n, NULL, NULL) != n) {
        free(bytes);
        return 0;
    }
    arg->bytes = bytes;
    arg->length = (size_t)n - 1;
    return 1;
}
#endif

static int ac_process_init(int argc, char **argv) {
#ifdef _WIN32
    /* The narrow CRT arguments may already have lost characters. Parse the
       original command line with the same CRT before encoding as UTF-8. */
    (void)argv;
    if (!__wargv && _configure_wide_argv(_crt_argv_unexpanded_arguments)) return 1;
    if (!__wargv || !ac_process_binary(stdin) || !ac_process_binary(stdout) ||
        !ac_process_binary(stderr)) return 1;
    argc = __argc;
#endif
    if (argc <= 1) return 0;
    ac_process_args = calloc((size_t)(argc - 1), sizeof *ac_process_args);
    if (!ac_process_args) return 1;
    for (int i = 1; i < argc; ++i) {
        ac_process_arg *arg = &ac_process_args[i - 1];
#ifdef _WIN32
        if (!ac_process_utf8(arg, __wargv[i])) {
            ac_process_clear_args();
            return 1;
        }
#else
        /* Keep the original POSIX path bytes, including non-ASCII names. */
        arg->bytes = argv[i];
        arg->length = strlen(argv[i]);
#endif
        ++ac_process_count;
    }
    return 0;
}

int32_t accord_host_process_argc(void) {
    return ac_process_count;
}

int32_t accord_host_process_arg_byte(int32_t index, int32_t offset) {
    if (index < 0 || index >= ac_process_count || offset < 0) return -2;
    const ac_process_arg *arg = &ac_process_args[index];
    if ((size_t)offset > arg->length) return -2;
    if ((size_t)offset == arg->length) return -1;
    return (unsigned char)arg->bytes[offset];
}

/* Failed opens also produce non-null, independently droppable handles. */
static unsigned char ac_process_failed, ac_process_missing;
typedef struct {
    FILE *stream;
    int writing;
} ac_process_file;

static ac_process_file *ac_process_live(void *p) {
    return p == &ac_process_failed || p == &ac_process_missing ? NULL : p;
}

#ifdef _WIN32
typedef wchar_t *ac_process_name;
static ac_process_name ac_process_native(const char *bytes) {
    const unsigned long strict = 8; /* MB_ERR_INVALID_CHARS */
    int n = MultiByteToWideChar(ac_process_cp_utf8, strict, bytes, -1, NULL, 0);
    if (!n || (size_t)n > SIZE_MAX / sizeof(wchar_t)) return NULL;
    wchar_t *path = malloc((size_t)n * sizeof *path);
    if (!path) return NULL;
    if (MultiByteToWideChar(ac_process_cp_utf8, strict, bytes, -1, path, n) == n)
        return path;
    free(path);
    return NULL;
}
static void ac_process_release_name(ac_process_name name) { free(name); }
#else
typedef const char *ac_process_name;
static ac_process_name ac_process_native(const char *bytes) { return bytes; }
static void ac_process_release_name(ac_process_name name) { (void)name; }
#endif

typedef enum {
    AC_OPEN_READ, AC_OPEN_TRUNCATE, AC_OPEN_EXCLUSIVE, AC_OPEN_APPEND
} ac_process_mode;

/* Allocate the wrapper before a destructive open. Classify absence from
   that open, without a second probe. */
static void *ac_process_open(const char *bytes, ac_process_mode mode) {
    if (!bytes || !*bytes) return &ac_process_failed;
    ac_process_file *file = malloc(sizeof *file);
    if (!file) return &ac_process_failed;
    ac_process_name name = ac_process_native(bytes);
    if (!name) {
        free(file);
        return &ac_process_failed;
    }
    errno = 0;
#ifdef _WIN32
    static const wchar_t *const modes[] = {L"rb", L"wb", L"wbx", L"ab"};
    file->stream = _wfsopen(name, modes[mode], _SH_DENYNO);
#else
    static const char *const modes[] = {"rb", "wb", "wbx", "ab"};
    file->stream = fopen(name, modes[mode]);
#endif
    int missing = errno == ENOENT;
    ac_process_release_name(name);
    if (!file->stream) {
        free(file);
        return missing ? &ac_process_missing : &ac_process_failed;
    }
#ifndef _WIN32
    struct stat info;
    if (fstat(fileno(file->stream), &info) || S_ISDIR(info.st_mode)) {
        fclose(file->stream);
        free(file);
        return &ac_process_failed;
    }
#endif
    file->writing = mode != AC_OPEN_READ;
    return file;
}

void *accord_host_process_open_arg(int32_t index) {
    if (index < 0 || index >= ac_process_count) return &ac_process_failed;
    return ac_process_open(ac_process_args[index].bytes, AC_OPEN_READ);
}

typedef struct {
    char *bytes;
    size_t length;
    size_t capacity;
    int failed;
} ac_process_path;

void *accord_host_process_path(void) {
    ac_process_path *path = malloc(sizeof *path);
    if (!path) return &ac_process_failed;
    *path = (ac_process_path){0};
    return path;
}

/* A rejected append invalidates the whole path. Ignoring an embedded NUL
   or an allocation failure must never open a valid but truncated prefix. */
int32_t accord_host_process_path_byte(void *handle, int32_t byte) {
    if (!handle || handle == &ac_process_failed) return 1;
    ac_process_path *path = handle;
    if (path->failed) return 1;
    if (byte <= 0 || byte > 255) goto fail;
    if (path->capacity - path->length < 2) {
        if (path->capacity > SIZE_MAX / 2) goto fail;
        size_t capacity = path->capacity ? 2 * path->capacity : 64;
        char *bytes = realloc(path->bytes, capacity);
        if (!bytes) goto fail;
        path->bytes = bytes;
        path->capacity = capacity;
    }
    ((unsigned char *)path->bytes)[path->length++] = (unsigned char)byte;
    path->bytes[path->length] = 0;
    return 0;
fail:
    path->failed = 1;
    return 1;
}

static const char *ac_process_bytes(void *handle) {
    if (!handle || handle == &ac_process_failed) return NULL;
    const ac_process_path *path = handle;
    return path->failed || !path->length ? NULL : path->bytes;
}

void *accord_host_process_open_path(void *handle) {
    return ac_process_open(ac_process_bytes(handle), AC_OPEN_READ);
}

void *accord_host_process_create_path(void *handle, int32_t exclusive) {
    if (exclusive != 0 && exclusive != 1) return &ac_process_failed;
    return ac_process_open(ac_process_bytes(handle), exclusive ? AC_OPEN_EXCLUSIVE : AC_OPEN_TRUNCATE);
}

void *accord_host_process_append_path(void *handle) {
    return ac_process_open(ac_process_bytes(handle), AC_OPEN_APPEND);
}

void accord_host_process_path_drop(void *handle) {
    if (!handle || handle == &ac_process_failed) return;
    ac_process_path *path = handle;
    free(path->bytes);
    free(path);
}

int32_t accord_host_process_status(void *handle) {
    if (handle == &ac_process_missing) return 2;
    ac_process_file *file = ac_process_live(handle);
    return !file || ferror(file->stream);
}

static int32_t ac_process_byte(FILE *stream) {
    int c = fgetc(stream);
    if (c != EOF) return c;
    return ferror(stream) ? -2 : -1;
}

int32_t accord_host_process_read(void *handle) {
    ac_process_file *file = ac_process_live(handle);
    if (!file || file->writing) return -2;
    return ac_process_byte(file->stream);
}

#ifdef AC_PROCESS_READ_CHUNK
accord_record_ProcessReadChunk accord_host_process_file_read(void *handle) {
    ac_process_file *file = ac_process_live(handle);
    accord_record_ProcessReadChunk block = {0};
    block.count = -1;
    if (!file || file->writing || ferror(file->stream)) return block;

    size_t n = fread(block.bytes, 1, sizeof block.bytes, file->stream);
    if (ferror(file->stream)) return block;
    block.count = (int32_t)n;
    return block;
}
#endif

#ifdef AC_PROCESS_CHUNK
int32_t accord_host_process_file_write(void *handle, accord_record_ProcessChunk chunk, size_t count) {
    ac_process_file *file = ac_process_live(handle);
    if (!file || !file->writing || count > sizeof chunk.bytes) return 1;
    return fwrite(chunk.bytes, 1, count, file->stream) != count || ferror(file->stream);
}
#endif

int32_t accord_host_process_file_sync(void *handle) {
    ac_process_file *file = ac_process_live(handle);
    if (!file || !file->writing || fflush(file->stream) != 0 || ferror(file->stream)) return 1;
#ifdef _WIN32
    return _commit(_fileno(file->stream)) != 0;
#else
    return fsync(fileno(file->stream)) != 0;
#endif
}

/* A failed fclose still consumes its stream. The two entry points serve
   checked ownership transfer and implicit scope cleanup respectively. */
int32_t accord_host_process_file_finish(void *handle) {
    ac_process_file *file = ac_process_live(handle);
    if (!file) return 1;
    int failed = fclose(file->stream) != 0;
    free(file);
    return failed;
}

void accord_host_process_close(void *handle) {
    (void)accord_host_process_file_finish(handle);
}

/* Require byte-identical parent prefixes, including the separator. Do not
   guess whether symlinks, relative aliases or drive names refer to one dir. */
static size_t ac_process_parent(const char *s) {
    size_t pos = 0;
    for (size_t i = 0; s[i]; ++i) {
        if (s[i] == '/') pos = i + 1;
#ifdef _WIN32
        if (s[i] == '\\') pos = i + 1;
#endif
    }
#ifdef _WIN32
    if (strchr(s + pos, ':')) return SIZE_MAX;
#endif
    if (!s[pos] || !strcmp(s + pos, ".") || !strcmp(s + pos, "..")) return SIZE_MAX;
    return pos;
}

int32_t accord_host_process_replace(void *source, void *target) {
    const char *src = ac_process_bytes(source), *dst = ac_process_bytes(target);
    if (!src || !dst || !strcmp(src, dst)) return 1;
    size_t n = ac_process_parent(src);
    if (n == SIZE_MAX || n != ac_process_parent(dst) || memcmp(src, dst, n)) return 1;
    ac_process_name from = ac_process_native(src), to = ac_process_native(dst);
    int failed = 1;
    if (from && to) {
#ifdef _WIN32
        unsigned long attr = GetFileAttributesW(from);
        if (attr != 0xffffffffUL && !(attr & 0x10UL))
            failed = !MoveFileExW(from, to, 1); /* MOVEFILE_REPLACE_EXISTING */
#else
        struct stat info;
        if (!stat(from, &info) && S_ISREG(info.st_mode)) failed = rename(from, to) != 0;
#endif
    }
    ac_process_release_name(from);
    ac_process_release_name(to);
    return failed;
}

int32_t accord_host_process_remove(void *handle) {
    const char *bytes = ac_process_bytes(handle);
    if (!bytes || ac_process_parent(bytes) == SIZE_MAX) return 1;
    ac_process_name name = ac_process_native(bytes);
    if (!name) return 1;
#ifdef _WIN32
    int failed = _wremove(name) != 0;
#else
    int failed = unlink(name) != 0;
#endif
    ac_process_release_name(name);
    return failed;
}

int32_t accord_host_process_stdin(void) {
#ifdef _WIN32
    if (_fileno(stdin) < 0) return -2;
#endif
    return ac_process_byte(stdin);
}

int32_t accord_host_process_write(int32_t stream, int32_t byte) {
    if ((stream != 1 && stream != 2) || byte < 0 || byte > 255) return 1;
    FILE *dest = stream == 1 ? stdout : stderr;
#ifdef _WIN32
    if (_fileno(dest) < 0) return 1;
#endif
    return fputc(byte, dest) == EOF;
}
