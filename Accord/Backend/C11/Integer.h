/* Values use 64-bit two's-complement bits and a separate mathematical sign.
   In particular UINT64_MAX and -1 have the same bits but different signs. */
enum ac_add_mode { AC_ADD, AC_WRAP, AC_SAT, AC_OVERFLOW };

/* high is the top bit, not 2^width, so width 64 never needs a shift by 64. */
static inline ac_value ac_int_wrap(uint64_t bits, uint64_t high, int is_signed) {
    uint64_t mask = high | (high - 1);
    int neg = is_signed && (bits & high);
    return ac_num(neg ? bits | ~mask : bits & mask, neg);
}

static inline ac_value ac_convert(ac_value a, unsigned width, int is_signed) {
    uint64_t high = UINT64_C(1) << (width - 1);
    ac_value out = ac_int_wrap(a.bits, high, is_signed);
    return ac_number_pair(out, ac_num(a.neg != out.neg || a.bits != out.bits, 0));
}

/* The checked input plan supplies equal operand types and 1 <= width <= 64.
   For signed i64 the cast operand always fits, including for INT64_MIN. */
static inline int64_t ac_signed_i64(ac_value v) {
    return v.neg ? -1 - (int64_t)~v.bits : (int64_t)v.bits;
}

static inline int ac_int_eq(ac_value a, ac_value b) {
    return a.neg == b.neg && a.bits == b.bits;
}

static inline int ac_int_lt(ac_value a, ac_value b) {
    return a.neg != b.neg ? a.neg : a.bits < b.bits;
}

static inline ac_value ac_int_shift(ac_value a, ac_value b, unsigned width, int is_signed, int left) {
    if (b.neg || b.bits >= width) ac_fail("SHIFT");
    uint64_t high = UINT64_C(1) << (width - 1);
    if (left) return ac_int_wrap(a.bits << b.bits, high, is_signed);
    /* Shift unsigned bits only. Complement twice to propagate a negative sign. */
    return ac_int_wrap(a.neg ? ~(~a.bits >> b.bits) : a.bits >> b.bits, high, is_signed);
}

static inline ac_value ac_int_add(ac_value a, ac_value b, unsigned width, int is_signed,
                                  enum ac_add_mode op) {
#if defined(__clang__)
    if (width == 64 && is_signed && op == AC_ADD) {
        int64_t result;
        if (__builtin_add_overflow(ac_signed_i64(a), ac_signed_i64(b), &result))
            ac_fail("OVERFLOW");
        return ac_num((uint64_t)result, result < 0);
    }
#endif
    uint64_t high = UINT64_C(1) << (width - 1);
    uint64_t upper = is_signed ? high - 1 : high | (high - 1);
    ac_value sum = ac_int_wrap(a.bits + b.bits, high, is_signed);
    int overflow = is_signed ? a.neg == b.neg && a.neg != sum.neg : sum.bits < a.bits;
    if (op == AC_OVERFLOW) return ac_number_pair(sum, ac_num(overflow, 0));
    if (overflow && op == AC_ADD) ac_fail("OVERFLOW");
    if (overflow && op == AC_SAT) return a.neg ? ac_num(0 - high, 1) : ac_num(upper, 0);
    return sum;
}

static inline ac_value ac_int_sub(ac_value a, ac_value b, unsigned width, int is_signed) {
    uint64_t high = UINT64_C(1) << (width - 1);
    ac_value diff = ac_int_wrap(a.bits - b.bits, high, is_signed);
    if (is_signed ? a.neg != b.neg && a.neg != diff.neg : ac_int_lt(a, b)) ac_fail("OVERFLOW");
    return diff;
}

static inline ac_value ac_int_mul(ac_value a, ac_value b, unsigned width, int is_signed) {
    uint64_t high = UINT64_C(1) << (width - 1);
    uint64_t upper = is_signed ? high - 1 : high | (high - 1);
    uint64_t x = a.neg ? 0 - a.bits : a.bits;
    uint64_t y = b.neg ? 0 - b.bits : b.bits;
    int neg = a.neg != b.neg;
    if (y && x > (neg ? high : upper) / y) ac_fail("OVERFLOW");
    uint64_t magnitude = x * y;
    return ac_num(neg ? 0 - magnitude : magnitude, neg && magnitude != 0);
}

/* C leaves both / and % undefined when the quotient is unrepresentable. */
static inline ac_value ac_i64_div(ac_value a, ac_value b, int rem) {
    int64_t x = ac_signed_i64(a), y = ac_signed_i64(b);
    if (!y) ac_fail("DIV_ZERO");
    if (x == INT64_MIN && y == -1) ac_fail("OVERFLOW");
    int64_t result = rem ? x % y : x / y;
    return ac_num((uint64_t)result, result < 0);
}

static inline ac_value ac_int_div(ac_value a, ac_value b, unsigned width, int rem) {
    uint64_t high = UINT64_C(1) << (width - 1);
    uint64_t x = a.neg ? 0 - a.bits : a.bits;
    uint64_t y = b.neg ? 0 - b.bits : b.bits;
    int neg = rem ? a.neg : a.neg != b.neg;
    if (!y) ac_fail("DIV_ZERO");
    /* The reference rejects a quotient overflow even for remainder. */
    if (a.neg && x == high && b.neg && y == 1) ac_fail("OVERFLOW");
    uint64_t magnitude = rem ? x % y : x / y;
    return ac_num(neg ? 0 - magnitude : magnitude, neg && magnitude != 0);
}
