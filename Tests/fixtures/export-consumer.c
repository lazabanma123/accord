/* Independent C caller. Exercise the generated header directly, without the v1 bridge. */
#include "accord-api.h"
#include "accord-api.h"
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#ifdef NDEBUG
#error This test requires assertions
#endif
#include <assert.h>

typedef accord_record_Chip8 Vm;
typedef accord_record_Rom Rom;
_Static_assert(sizeof(Vm) == 6218 && _Alignof(Vm) == 2, "Chip8 size/alignment");
_Static_assert(sizeof(Rom) == 3584, "ROM capacity");
#define FIELD(member, offset, bytes) \
    _Static_assert(offsetof(Vm, member) == (offset) && \
                   sizeof(((Vm *)0)->member) == (bytes), "Chip8." #member)
FIELD(ram, 0, 4096);
FIELD(screen, 4096, 2048);
FIELD(regs, 6144, 16);
FIELD(keys, 6160, 16);
FIELD(stack, 6176, 32);
FIELD(pc, 6208, 2);
FIELD(index, 6210, 2);
FIELD(sp, 6212, 1);
FIELD(delay, 6213, 1);
FIELD(sound, 6214, 1);
FIELD(seed, 6216, 2);
#undef FIELD

/* Padding bytes are unspecified. Compare the declared fields only. */
static void equal_state(const Vm *a, const Vm *b) {
    assert(!memcmp(a->ram, b->ram, sizeof a->ram));
    assert(!memcmp(a->screen, b->screen, sizeof a->screen));
    assert(!memcmp(a->keys, b->keys, sizeof a->keys));
    assert(!memcmp(a->regs, b->regs, sizeof a->regs));
    assert(!memcmp(a->stack, b->stack, sizeof a->stack));
    assert(a->pc == b->pc && a->index == b->index && a->sp == b->sp);
    assert(a->delay == b->delay && a->sound == b->sound && a->seed == b->seed);
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "null")) {
        (void)chip8_tick(NULL);
        return 2;
    }
    Vm a, b = {0};
    memset(&a, 0x55, sizeof a);
    Rom rom = {{0x6a, 0xff, 0x7a, 0x05, 0xfa, 0x18, 0x12, 0x00}};
    Rom saved = rom;
    Vm reset = {0};
    reset.pc = 0x200;
    reset.seed = 1;
    memcpy(reset.ram + reset.pc, rom.bytes, 8);
    assert(chip8_load_image(&a, &rom, 8) == 0);
    equal_state(&a, &reset);
    assert(chip8_load_image(&b, &rom, 8) == 0);
    assert(chip8_step(&a) == 0 && a.regs[10] == 0xff);
    assert(chip8_step(&a) == 0 && a.regs[10] == 4);
    assert(chip8_step(&a) == 0 && a.sound == 4 && a.pc == 0x206);
    a.delay = 1;
    assert(chip8_tick(&a) == 4 && a.sound == 3 && a.delay == 0);
    assert(chip8_step(&a) == 0 && a.pc == 0x200);
    chip8_keys(&a, 0xa55a);
    for (unsigned i = 0; i < 16; ++i) assert(a.keys[i] == ((0xa55au >> i) & 1u));
    equal_state(&b, &reset);
    assert(chip8_tick(&b) == 0 && !b.sound && !b.delay);

    a.stack[15] = 0xabcd;
    a.ram[4095] = 0x5a;
    a.screen[2047] = 1;
    Vm before = a;
    assert(chip8_load_image(&a, &rom, 0) == 6);
    equal_state(&a, &before);
    assert(chip8_load_image(&a, &rom, sizeof rom.bytes + 1) == 6);
    equal_state(&a, &before);
    assert(chip8_load_image(&a, &rom, 8) == 0);
    equal_state(&a, &reset);
    assert(!memcmp(saved.bytes, rom.bytes, sizeof rom.bytes));

    /* A full-length load must preserve the last byte. A clipped sprite drawn
       twice clears the same pixel and raises the collision flag. */
    Rom draw = {{0xaF, 0xff, 0xd0, 0x11, 0xd0, 0x11, 0xd0, 0x12}};
    draw.bytes[3583] = 0xff;
    assert(chip8_load_image(&a, &draw, sizeof draw.bytes) == 0);
    assert(a.ram[4095] == 0xff);
    a.regs[0] = 63;
    a.regs[1] = 31;
    assert(chip8_step(&a) == 0 && a.index == 4095);
    assert(chip8_step(&a) == 0 && a.screen[2047] && !a.regs[15]);
    for (size_t i = 0; i < 2047; ++i) assert(!a.screen[i]);
    assert(chip8_step(&a) == 0 && !a.screen[2047] && a.regs[15]);
    before = a;
    assert(chip8_step(&a) == 2);
    equal_state(&a, &before);
    a.pc = 4095;
    before = a;
    assert(chip8_step(&a) == 2);
    equal_state(&a, &before);
    a.pc = 0x200;
    a.ram[0x200] = 0x81;
    before = a;
    assert(chip8_step(&a) == 3);
    equal_state(&a, &before);
    equal_state(&b, &reset);
    puts("PASS exported ABI / layout, reset, isolation, reload, clipping, errors");
    return 0;
}
