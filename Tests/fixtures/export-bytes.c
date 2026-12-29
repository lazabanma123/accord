#include "api.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static uint8_t bytes[260];
static int reenter, calls;

void accord_host_touch(ac_slice_u8 v) {
    if (!v.len) {
        assert(v.ptr == NULL);
        return;
    }
    assert(v.len == 257 && v.ptr == bytes + 2);
    if (reenter) (void)pool_size((ac_const_slice_u8){v.ptr, v.len});
    memset(v.ptr, 0x33, v.len);
    ++calls;
}

void accord_host_inspect(ac_const_slice_u8 v) {
    assert(v.ptr == bytes + 1 && v.len == 258);
    assert(pool_read(v, 1) == 0x33);
    ++calls;
}

int main(int argc, char **argv) {
    ac_slice_u8 pool = {bytes + 1, 258};
    ac_const_slice_u8 view = {pool.ptr, pool.len};
    if (argc > 1) {
        const char *mode = argv[1];
        if (!strcmp(mode, "null")) (void)pool_size((ac_const_slice_u8){NULL, 1});
        if (!strcmp(mode, "span")) (void)pool_size((ac_const_slice_u8){view.ptr, SIZE_MAX});
        if (!strcmp(mode, "wrap")) (void)pool_size((ac_const_slice_u8){(const uint8_t *)(UINTPTR_MAX-1), 8});
        if (!strcmp(mode, "read")) (void)pool_read(view, SIZE_MAX);
        if (!strcmp(mode, "write")) pool_write(pool, pool.len, 42);
        if (!strcmp(mode, "value")) pool_write(pool, 2, 256);
        if (!strcmp(mode, "slice")) (void)pool_visit(pool, 1, SIZE_MAX);
        if (!strcmp(mode, "start")) (void)pool_inspect(view, SIZE_MAX, 0);
        if (!strcmp(mode, "alias")) pool_copy(view, (ac_slice_u8){pool.ptr + pool.len - 1, 2});
        if (!strcmp(mode, "mixed")) (void)pool_mixed(pool, pool.ptr + 1);
        if (!strcmp(mode, "nested")) {
            reenter = 1;
            (void)pool_visit(pool, 1, 257);
        }
        return 2;
    }
    bytes[0] = 0xcc; bytes[259] = 0xdd;
    assert(pool_init(pool, (uintptr_t)bytes) == 0 && bytes[1] == 0);
    assert(pool_init(pool, (uintptr_t)pool.ptr) == 258);
    assert(bytes[1] == 0xa5 && bytes[258] == 0x5a);
    assert(pool_read(view, 257) == 0x5a);
    assert(pool_sum(view, view) == 330);
    pool_copy((ac_const_slice_u8){bytes + 1, 1}, (ac_slice_u8){bytes + 2, 1});
    assert(bytes[2] == 0xa5);
    assert(pool_visit(pool, 1, 257) == 0x33);
    assert(pool_inspect(view, 0, 258) == 258);
    assert(calls == 2 && bytes[0] == 0xcc && bytes[259] == 0xdd);
    assert(bytes[1] == 0xa5 && bytes[258] == 0x33);
    assert(pool_size((ac_const_slice_u8){NULL, 0}) == 0);
    assert(pool_visit((ac_slice_u8){NULL, 0}, 0, 0) == 0);
    assert(pool_mixed(pool, bytes) == 258);
    puts("PASS ByteView");
    return 0;
}
