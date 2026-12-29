/* Keep f64 values as unmodified bit patterns across storage and calls.
   memcpy avoids strict aliasing violations and keeps signed zero intact. */
#include <float.h>
#include <string.h>

_Static_assert(sizeof(double) == sizeof(uint64_t) && FLT_RADIX == 2 && DBL_MANT_DIG == 53 &&
               DBL_MAX_EXP == 1024 && DBL_MIN_EXP == -1021, "f64 requires binary64");

static inline double ac_float_read(ac_value x) {
    double d;
    memcpy(&d, &x.bits, sizeof d);
    return d;
}

static inline ac_value ac_float_unchecked(double d) {
    uint64_t bits;
    memcpy(&bits, &d, sizeof bits);
    return ac_num(bits, 0);
}

static inline ac_value ac_float_result(double d) {
    /* Keep the selection in binary64 until the canonical bits are needed. */
    uint64_t canonical = UINT64_C(0x7ff8000000000000);
#if defined(__clang__)
    if (__builtin_expect(d != d, 0)) memcpy(&d, &canonical, sizeof d);
#else
    if (d != d) memcpy(&d, &canonical, sizeof d);
#endif
    return ac_float_unchecked(d);
}

static inline ac_value ac_i64_to_f64(ac_value v) {
    return ac_float_unchecked((double)ac_signed_i64(v));
}

static inline ac_value ac_i64_unchecked(double x) {
    int64_t n = (int64_t)x;
    return ac_num((uint64_t)n, n < 0);
}

static inline ac_value ac_f64_to_i64(ac_value v) {
    double x = ac_float_read(v);
    if (!(x >= -9223372036854775808.0 && x < 9223372036854775808.0)) ac_fail("OVERFLOW");
    return ac_i64_unchecked(x);
}

static inline ac_value ac_f64_finite(ac_value v) {
    return ac_num(((v.bits >> 52) & 2047) != 2047, 0);
}

static inline ac_value ac_float_div(ac_value a, ac_value b) {
    double x = ac_float_read(a), y = ac_float_read(b);
    if (y == 0.0) {
        if (x == 0.0 || x != x) return ac_num(UINT64_C(0x7ff8000000000000), 0);
        uint64_t sign = (a.bits ^ b.bits) & UINT64_C(0x8000000000000000);
        return ac_num(sign | UINT64_C(0x7ff0000000000000), 0);
    }
    return ac_float_result(x / y);
}
