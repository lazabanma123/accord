/* A hint only. A failed guard always executes the fully checked loop. */
#if defined(__clang__)
#define AC_DENSE_LIKELY(x) __builtin_expect((x), 1)
#else
#define AC_DENSE_LIKELY(x) (x)
#endif

/* A non-owning view for a certified loop. Preparation cannot fail: a callee
   may return early without accessing a cell. No element is cached. */
typedef struct {
    unsigned char *items;
    size_t length;
    int missing, invalid, mismatch, rc;
} ac_dense_view;

static inline ac_dense_view ac_dense_prepare(const ac_cell *p, uint64_t stride, uint64_t alignment) {
    ac_dense_view view = {0};
    if (!p) {
        view.missing = 1;
        return view;
    }
    view.invalid = !stride || ((p->value.cursor != 0) | (p->value.alignment < alignment) |
                                  (p->length > p->value.bits / stride));
    view.mismatch = p->dense_stride != stride;
    view.length = p->length;
    view.items = (unsigned char *)p->items;
    view.rc = ac_rc_key(p->value) != NULL;
    return view;
}

/* Successful unsigned increments preserve nonnegativity. Compare full-width
   values before converting an index to size_t, including on 32-bit hosts. */
static inline int ac_dense_covers(ac_dense_view view, ac_value index,
                                  ac_value limit, ac_value logical) {
    return !view.missing && !view.invalid && !view.mismatch && !view.rc &&
           !index.neg && !limit.neg && !logical.neg &&
           limit.bits <= logical.bits && limit.bits <= view.length;
}

/* Rematerialize only a canonical number at the fallback call. Preserve
   every field of layouts, records and Rc keys, including numeric tags. */
static inline ac_value ac_dense_index(ac_value v) {
    if (ac_plain_number(v) && v.number == 1 && v.neg <= 1 && !v.small_count && !v.small_signs)
        return ac_num(v.bits, v.neg);
    return v;
}

static inline unsigned char *ac_dense_view_at(ac_dense_view view, ac_value index, uint64_t stride) {
    if (view.missing | view.invalid | view.mismatch) {
        if (view.missing) ac_fail("RESOURCE");
        if (view.invalid) ac_fail("BUFFER");
        if (index.neg || index.bits >= view.length) ac_fail("BOUNDS");
        ac_fail("BUFFER");
    }
    if (index.neg || index.bits >= view.length) ac_fail("BOUNDS");
    return view.items + (size_t)index.bits * (size_t)stride;
}

static inline int ac_dense_growth(const ac_cell *p, ac_value limit, ac_value logical,
                                  uint64_t stride, uint64_t alignment, uint64_t ceiling) {
    /* Check the initialized prefix once. A failed probe must leave the
       original partial writes and first error in order. */
    ac_dense_view v = ac_dense_prepare(p, stride, alignment);
    if (!ac_dense_covers(v, ac_num(0, 0), limit, logical) || !v.items ||
        limit.bits > SIZE_MAX / stride) return 0;
    for (size_t i = 0; i < (size_t)limit.bits; ++i) {
        if (ac_load_number(v.items + i * stride, (size_t)stride, 0).bits > ceiling) return 0;
    }
    return 1;
}

static inline int ac_dense_pair(const ac_cell *p, ac_value limit, ac_value logical,
                                uint64_t stride, uint64_t alignment, uint64_t ceiling,
                                uint64_t delta, size_t left, size_t right, size_t bytes,
                                size_t integer, size_t real, unsigned power) {
    ac_dense_view v = ac_dense_prepare(p, stride, alignment);
    if (!ac_dense_covers(v, ac_num(0, 0), limit, logical) || !v.items ||
        limit.bits > SIZE_MAX / stride) return 0;
    for (size_t i = 0; i < (size_t)limit.bits; ++i) {
        const unsigned char *row = v.items + i * (size_t)stride;
        uint64_t x = ac_load_number(row + left, bytes, 0).bits;
        uint64_t y = ac_load_number(row + right, bytes, 0).bits;
        if (x > y || y > ceiling || y - x > delta) return 0;
        if (power) {
            /* Signless binary64 bits are ordered by magnitude. Reject infinities
               and NaNs without evaluating them or changing the original bits. */
            ac_value n = ac_load_number(row + integer, 8, 1);
            uint64_t f = ac_load_number(row + real, 8, 0).bits;
            if ((n.neg ? UINT64_C(0) - n.bits : n.bits) > (UINT64_C(1) << power) ||
                (f & (UINT64_MAX >> 1)) > ((UINT64_C(1023) + power) << 52)) return 0;
        }
    }
    return 1;
}
