/* The plan owns each temporary until it is consumed. Immutable records and
   closures can share payloads. Resource ownership lives separately in ac_cell. */
#include <stddef.h>

/* Keep the recursive record walk out of every generated store and return.
   Ordinary values still fold to an empty operation. */
#if defined(__clang__)
#define AC_COLD_PATH __attribute__((noinline))
#else
#define AC_COLD_PATH
#endif

typedef struct ac_value {
    uint64_t bits;
    /* The low three bits of small_count hold the field count. For counts
       5..7 its upper bits select the one field with an explicit high word,
       or 7 for none. Inline records reuse the layout words for field data. */
    uint8_t neg, number, small_count, small_signs;
    uint64_t alignment, cursor;
    struct ac_record *record;
    /* Str uses bits for the byte length and this slot for static data. */
    union { uint64_t fourth; const unsigned char *text; };
} ac_value;

typedef ac_value (*ac_code)(ac_value *);
/* A borrowed buffer and a copied argument can both expose the same record.
   Keep the serial ABI cheap. MSVC's C mode does not require stdatomic.h. */
#if defined(AC_WITH_TASKS) && defined(_MSC_VER)
typedef volatile long long ac_refcount;
long long _InterlockedIncrement64(volatile long long *);
long long _InterlockedDecrement64(volatile long long *);
long long _InterlockedCompareExchange64(volatile long long *, long long, long long);
#define AC_REFS(p) _InterlockedCompareExchange64(&(p)->refs, 0, 0)
#define AC_INC(p) _InterlockedIncrement64(&(p)->refs)
#define AC_DEC(p) _InterlockedDecrement64(&(p)->refs)
#else
#ifdef AC_WITH_TASKS
#include <stdatomic.h>
typedef _Atomic size_t ac_refcount;
#else
typedef size_t ac_refcount;
#endif
#define AC_REFS(p) ((p)->refs)
#define AC_INC(p) (++(p)->refs)
#define AC_DEC(p) (--(p)->refs)
#endif

typedef struct ac_record {
    ac_refcount refs;
    size_t count, arity;
    ac_code code;
    struct ac_record *next;
    ac_value items[];
} ac_record;

#ifdef ACCORD_AUDIT
static AC_LOCAL size_t ac_records;
#endif

static inline ac_value ac_num(uint64_t bits, int neg) {
    ac_value v = {0};
    v.bits = bits;
    v.neg = (uint8_t)(neg != 0);
    v.number = 1;
    return v;
}

static inline ac_value ac_text(const char *data, uint64_t len) {
    ac_value v = {0};
    v.text = (const unsigned char *)data;
    v.bits = len;
    return v;
}

static inline ac_value ac_text_byte(ac_value s, ac_value i) {
    if (i.neg || i.bits >= s.bits) ac_fail("BOUNDS");
    return ac_num(s.text[i.bits], 0);
}

static inline ac_value ac_copy(ac_value v) {
    if (v.record && !AC_INC(v.record)) ac_fail("OVERFLOW");
    return v;
}

/* Use the dead records as a work list, including chains of captured closures. */
static inline AC_COLD_PATH void ac_drop_record(ac_record *p) {
    if (AC_DEC(p)) return;
    while (p) {
        ac_record *next = p->next;
        for (size_t i = 0; i < p->count; ++i) {
            ac_record *q = p->items[i].record;
            if (q && !AC_DEC(q)) {
                q->next = next;
                next = q;
            }
        }
#ifdef ACCORD_AUDIT
        --ac_records;
#endif
        free(p);
        p = next;
    }
}

static inline void ac_drop(ac_value v) {
    if (v.record) ac_drop_record(v.record);
}

static inline ac_value ac_record_new(size_t n) {
    if (n > (SIZE_MAX - sizeof(ac_record)) / sizeof(ac_value)) ac_fail("OOM");
    ac_record *p = malloc(sizeof *p + n * sizeof(ac_value));
    if (!p) ac_fail("OOM");
    p->refs = 1;
    p->count = n;
    p->arity = 0;
    p->code = NULL;
    p->next = NULL;
#ifdef ACCORD_AUDIT
    ++ac_records;
#endif
    ac_value v = {0};
    v.record = p;
    return v;
}

/* Empty records and layouts can also have zero bits and a null record. */
static inline int ac_plain_number(ac_value v) {
    return v.number && !v.alignment && !v.cursor && !v.record;
}

/* In a vector each stored item already owns its reference. Compact a flat
   numeric record once, leaving general records and their ownership intact. */
static inline ac_value ac_vector_value(ac_value v) {
    const ac_record *p = v.record;
    if (!AC_VECTOR_VALUES || !p || p->code || p->count < 5 || p->count > 7) return v;
    uint32_t low[7] = {0}, extra = 0;
    unsigned wide = 7, signs = 0;
    for (size_t i = 0; i < p->count; ++i) {
        ac_value field = p->items[i];
        if (!ac_plain_number(field)) return v;
        uint32_t high = (uint32_t)(field.bits >> 32);
        if (high != (field.neg ? UINT32_MAX : 0)) {
            if (wide != 7) return v;
            wide = (unsigned)i;
            extra = high;
        }
        low[i] = (uint32_t)field.bits;
        signs |= (unsigned)field.neg << i;
    }
    ac_value out = {0};
    out.small_count = (uint8_t)((wide << 3) | p->count);
    out.small_signs = (uint8_t)signs;
    out.bits = low[0] | ((uint64_t)low[1] << 32);
    out.alignment = low[2] | ((uint64_t)low[3] << 32);
    out.cursor = low[4] | ((uint64_t)low[5] << 32);
    out.fourth = low[6] | ((uint64_t)extra << 32);
    ac_drop(v);
    return out;
}

static inline ac_value ac_inline_record(size_t n, const ac_value *items, unsigned signs) {
    ac_value small = {0};
    small.small_count = (uint8_t)n;
    small.small_signs = (uint8_t)signs;
    small.bits = items[0].bits;
    if (n > 1) small.alignment = items[1].bits;
    if (n > 2) small.cursor = items[2].bits;
    if (n > 3) small.fourth = items[3].bits;
    return small;
}

static inline ac_value ac_pack(size_t n, const ac_value *items) {
    /* An empty data record has no fields or identity. A function with no
       captures still needs its code and arity in ac_record_new(0). */
    if (n == 0) return (ac_value){0};
    if (n <= 4) {
        size_t i = 0;
        unsigned signs = 0;
        while (i < n && ac_plain_number(items[i])) {
            signs |= (unsigned)items[i].neg << i;
            ++i;
        }
        if (i == n) {
            return ac_inline_record(n, items, signs);
        }
    }
    ac_value v = ac_record_new(n);
    for (size_t i = 0; i < n; ++i) v.record->items[i] = items[i];
    return v;
}

static inline ac_value ac_number_pair(ac_value a, ac_value b) {
    ac_value items[2] = {a, b};
    return ac_inline_record(2, items, a.neg | (b.neg << 1));
}

/* Borrow one field. Its owner must outlive this result, including FFI reads. */
static inline ac_value ac_peek(ac_value v, size_t i) {
    if (v.small_count) {
#if AC_VECTOR_VALUES
        if (i >= (v.small_count & 7u)) ac_fail("FIELD");
        if (v.small_count > 4) {
            unsigned neg = (v.small_signs >> i) & 1u;
            uint64_t pair = i < 2 ? v.bits : i < 4 ? v.alignment :
                            i < 6 ? v.cursor : v.fourth;
            uint32_t low = (uint32_t)(pair >> (32 * (i & 1)));
            uint64_t high = i == (v.small_count >> 3) ? v.fourth >> 32 :
                            neg ? UINT32_MAX : 0;
            return ac_num(low | (high << 32), (int)neg);
        }
#else
        if (i >= v.small_count) ac_fail("FIELD");
#endif
        uint64_t bits = i == 0 ? v.bits : i == 1 ? v.alignment :
                        i == 2 ? v.cursor : v.fourth;
        return ac_num(bits, (v.small_signs >> i) & 1);
    }
    if (!v.record || i >= v.record->count) ac_fail("FIELD");
    return v.record->items[i];
}

static inline ac_value ac_field(ac_value v, size_t i) {
    ac_value x = ac_copy(ac_peek(v, i));
    ac_drop(v);
    return x;
}

static inline ac_value ac_function(ac_code code, size_t arity) {
    ac_value v = ac_record_new(0);
    v.record->code = code;
    v.record->arity = arity;
    return v;
}

/* Callees take ownership of arguments. A partially applied function must
   remain reusable, so each invocation takes a copy of its bound prefix. */
static inline ac_value ac_apply(ac_value fn, size_t n, const ac_value *args) {
    ac_record *p = fn.record;
    if (!p || !p->code || n > p->arity - p->count) ac_fail("ARITY");
    size_t total = p->count + n;
    ac_value bound = ac_record_new(total);
    ac_record *q = bound.record;
    q->arity = p->arity;
    q->code = p->code;
    for (size_t i = 0; i < p->count; ++i) q->items[i] = ac_copy(p->items[i]);
    for (size_t i = 0; i < n; ++i) q->items[p->count + i] = args[i];
    ac_drop(fn);
    if (total < q->arity) return bound;
    ac_value result = q->code(q->items);
    q->count = 0;
    ac_drop(bound);
    return result;
}
