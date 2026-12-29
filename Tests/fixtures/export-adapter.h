/* Bridge the old caller's slice and type names to the generated fixed-array ABI. */
#ifndef EXPORT_CHIP8_ADAPTER_H
#define EXPORT_CHIP8_ADAPTER_H
#include "accord-api.h"
#include <string.h>

typedef accord_record_Chip8 accord_src__state__Chip8;
typedef struct ac_slice_u8 { uint8_t *ptr; size_t len; } ac_slice_u8;
enum { CHIP8_OK = 0, CHIP8_WAITING = 1, CHIP8_WIDTH = 64, CHIP8_HEIGHT = 32,
       CHIP8_ROM_LIMIT = sizeof(((accord_record_Rom *)0)->bytes) };

static inline int32_t chip8_load(accord_record_Chip8 *vm, ac_slice_u8 rom) {
    if (!vm || (!rom.ptr && rom.len)) return 6;
    accord_record_Rom input = {0};
    if (rom.len && rom.len <= sizeof input.bytes) memcpy(input.bytes, rom.ptr, rom.len);

    /* The original caller may supply uninitialized memory. A mut argument must
       already be initialized. Only copy the completed state back on success. */
    accord_record_Chip8 next = {0};
    int32_t status = chip8_load_image(&next, &input, rom.len);
    if (status == CHIP8_OK) *vm = next;
    return status;
}
#endif
