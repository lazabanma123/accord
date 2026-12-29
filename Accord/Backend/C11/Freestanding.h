/* All reachable operations have been checked before choosing this ABI.
   The only pair is an integer result and its overflow flag. No value
   contains a pointer, a reference count or an allocation to release. */
#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint64_t bits;
    uint8_t neg, paired, overflow;
} ac_value;

/* ByteView storage belongs to the caller for the entire synchronous call. */
typedef struct { const void *handle; } ac_cell;

static inline _Noreturn void ac_fail(const char *why) {
    /* Keep the reason at the trap without a console or mutable global state. */
    const char *volatile reason = why;
    (void)reason;
    __builtin_trap();
}

static inline ac_value ac_num(uint64_t bits, int neg) {
    return (ac_value){bits, (uint8_t)(neg != 0), 0, 0};
}

static inline ac_value ac_number_pair(ac_value value, ac_value overflow) {
    value.paired = 1;
    value.overflow = (uint8_t)overflow.bits;
    return value;
}

static inline ac_value ac_field(ac_value v, size_t i) {
    if (!v.paired || i > 1) ac_fail("FIELD");
    return i ? ac_num(v.overflow, 0) : ac_num(v.bits, v.neg);
}
