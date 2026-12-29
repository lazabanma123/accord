#include <string.h>

/* Arrays share the immutable record lifetime. The flexible tail holds integer
   bytes in native byte order. A zero item count keeps ac_drop out of the tail. */
static inline ac_value ac_array_from(const void *source, size_t count, size_t width) {
    if (!count || (width != 1 && width != 2 && width != 4 && width != 8)) ac_fail("LAYOUT");
    if (count > SIZE_MAX / width) ac_fail("OVERFLOW");
    size_t bytes = count * width;
    ac_value v = ac_record_new(1 + (bytes - 1) / sizeof(ac_value));
    v.record->count = 0;
    v.bits = count;
    v.alignment = width;
    if (source) memcpy(v.record->items, source, bytes);
    return v;
}

static inline const unsigned char *ac_array_data(ac_value v, size_t count, size_t width) {
    if (!v.record || v.bits != count || v.alignment != width) ac_fail("LAYOUT");
    return (const unsigned char *)v.record->items;
}

/* memcpy handles unaligned fields of packed C records and arbitrary byte order. */
static inline void ac_array_write(unsigned char *p, size_t width, uint64_t bits) {
    switch (width) {
    case 1: *p = (uint8_t)bits; break;
    case 2: { uint16_t x = (uint16_t)bits; memcpy(p, &x, sizeof x); break; }
    case 4: { uint32_t x = (uint32_t)bits; memcpy(p, &x, sizeof x); break; }
    case 8: memcpy(p, &bits, sizeof bits); break;
    default: ac_fail("LAYOUT");
    }
}

static inline ac_value ac_array_repeat(uint64_t count, size_t width, ac_value x) {
    if (count > SIZE_MAX) ac_fail("OVERFLOW");
    ac_value v = ac_array_from(NULL, (size_t)count, width);
    unsigned char *p = (unsigned char *)v.record->items;
    size_t bytes = (size_t)count * width;
    if (width == 1 || !x.bits) memset(p, (uint8_t)x.bits, bytes);
    else for (size_t i = 0; i < bytes; i += width) ac_array_write(p + i, width, x.bits);
    return v;
}

static inline ac_value ac_load_number(const unsigned char *p, size_t width, int is_signed) {
    uint64_t bits = 0;
    switch (width) {
    case 1: bits = *p; break;
    case 2: { uint16_t x; memcpy(&x, p, sizeof x); bits = x; break; }
    case 4: { uint32_t x; memcpy(&x, p, sizeof x); bits = x; break; }
    case 8: memcpy(&bits, p, sizeof bits); break;
    default: ac_fail("LAYOUT");
    }
    return ac_int_wrap(bits, UINT64_C(1) << (8 * width - 1), is_signed);
}

static inline ac_value ac_array_get(ac_value v, ac_value index, int is_signed) {
    if (index.neg || index.bits >= v.bits) ac_fail("BOUNDS");
    size_t width = (size_t)v.alignment;
    const unsigned char *p = ac_array_data(v, (size_t)v.bits, width) + index.bits * width;
    ac_value result = ac_load_number(p, width, is_signed);
    ac_drop(v);
    return result;
}

static inline ac_value ac_array_set(ac_value v, ac_value index, ac_value x) {
    if (index.neg || index.bits >= v.bits) ac_fail("BOUNDS");
    size_t width = (size_t)v.alignment;
    const unsigned char *source = ac_array_data(v, (size_t)v.bits, width);
    if (AC_REFS(v.record) > 1) {
        ac_value next = ac_array_from(source, (size_t)v.bits, width);
        ac_drop(v);
        v = next;
    }
    ac_array_write((unsigned char *)v.record->items + index.bits * width, width, x.bits);
    return v;
}
