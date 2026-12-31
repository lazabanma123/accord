/* An active slot owns a value or a child, never both. The generated code
   transfers slots into and out of cells. Slot transfers do not change audit counts. */
typedef struct ac_cell ac_cell;
typedef struct ac_slot {
    ac_value v;
    ac_cell *r;
} ac_slot;

struct ac_cell {
    ac_value value;
#ifdef AC_WITH_TASKS
    struct ac_task *task;
#endif
#ifdef AC_WITH_HOST
    void *handle;  /* The checked cleanup operation calls the host before ac_free. */
#endif
    ac_slot *items;
    size_t length, capacity;
    /* Nonzero only for raw scalar/flat Copy vectors. No child slots to visit. */
    size_t dense_stride;
    ac_cell *parent; /* Used only during destruction. */
};

/* A fallible request reserves the slot before choosing the success branch.
   It becomes an active resource only at the corresponding fresh operation. */
static inline ac_cell *ac_try_cell(void) {
    return malloc(sizeof(ac_cell));
}

static inline ac_cell *ac_init_cell(ac_cell *p, ac_value v) {
    if (!p) ac_fail("OOM");
    *p = (ac_cell){.value = v};
#ifdef ACCORD_AUDIT
    ++ac_allocations;
#endif
    return p;
}

static inline ac_cell *ac_new(ac_value v) {
    return ac_init_cell(ac_try_cell(), v);
}

static inline ac_cell *ac_duplicate(const ac_cell *p) {
    if (!p) return NULL; /* Inactive variant. */
    if (p->items) ac_fail("CLONE");
    return ac_new(ac_copy(p->value));
}

static inline ac_value ac_read(const ac_cell *p) {
    if (!p) ac_fail("RESOURCE");
    return ac_copy(p->value);
}

static inline void ac_write(ac_cell *p, ac_value v) {
    if (!p) ac_fail("RESOURCE");
    ac_drop(p->value);
    p->value = v;
}

/* Iterative postorder in field order. A dying parent no longer grows, so
   capacity can hold the resume index. Cleanup needs no extra allocation. */
static inline void ac_free(ac_cell *p) {
    size_t i = 0;
    while (p) {
#ifdef AC_WITH_TASKS
        if (p->task) ac_fail("TASK_PENDING");
#endif
        if (!p->dense_stride && i < p->length) {
            ac_slot item = p->items[i++];
            if (item.r) {
                p->capacity = i;
                item.r->parent = p;
                p = item.r;
                i = 0;
            } else ac_drop(item.v);
            continue;
        }
        ac_drop(p->value);
        free(p->items);
        ac_cell *parent = p->parent;
        free(p);
#ifdef ACCORD_AUDIT
        ++ac_releases;
#endif
        p = parent;
        if (p) i = p->capacity;
    }
}

/* The layout is a logical bound. Never allocate an untrusted size eagerly.
   Grow with the initialized prefix, capped at the logical capacity. */
static inline void ac_ensure_space(ac_cell *p, size_t n, size_t width, uint64_t limit) {
    if (n <= p->capacity) return;
    size_t max = SIZE_MAX / width;
    if (limit < max) max = (size_t)limit;
    if (n > max) ac_fail("OOM");
    size_t cap = p->capacity > max / 2 ? max : 2 * p->capacity;
    if (cap < n) cap = n;
    ac_slot *items = realloc(p->items, cap * width);
    if (!items) ac_fail("OOM");
    p->items = items;
    p->capacity = cap;
}

static inline void ac_seal(ac_cell *p, ac_slot *fields, size_t n) {
    if (!p || p->length || p->dense_stride) ac_fail("RESOURCE");
    ac_ensure_space(p, n ? n : 1, sizeof(ac_slot), n ? n : 1);
    for (size_t i = 0; i < n; ++i) p->items[i] = fields[i];
    p->length = n;
}

static inline void ac_open(ac_cell *p, ac_slot *out, size_t n) {
    if (!p || !p->items || p->dense_stride || n != p->length) ac_fail("RESOURCE");
    for (size_t i = 0; i < n; ++i) out[i] = p->items[i];
    /* The empty shell owns its storage until free or reseal. A lexical
       projection can put back the same fields without allocating. */
    p->length = 0;
}

static inline const ac_slot *ac_slot_at(const ac_cell *p, ac_value index) {
    if (!p || !p->items || p->dense_stride || index.neg || index.bits >= p->length) ac_fail("BOUNDS");
    return &p->items[index.bits];
}

static inline void ac_check_buffer(const ac_cell *p, uint64_t stride, uint64_t alignment) {
    if (!p || p->value.cursor || p->value.alignment < alignment ||
        !stride || p->length > p->value.bits / stride) ac_fail("BUFFER");
}

static inline void ac_append(ac_cell *p, ac_slot item, uint64_t stride, uint64_t alignment) {
    ac_check_buffer(p, stride, alignment);
    if (p->length == p->value.bits / stride) ac_fail("BOUNDS");
    if (p->length == SIZE_MAX) ac_fail("OOM");
    if (p->dense_stride) ac_fail("BUFFER");
    ac_ensure_space(p, p->length + 1, sizeof(ac_slot), p->value.bits / stride);
    if (!item.r) item.v = ac_vector_value(item.v);
    p->items[p->length++] = item;
}

static inline ac_slot ac_take(ac_cell *p, uint64_t stride, uint64_t alignment) {
    ac_check_buffer(p, stride, alignment);
    if (!p->length) ac_fail("BOUNDS");
    if (p->dense_stride) ac_fail("BUFFER");
    return p->items[--p->length];
}

/* swap-last + take, and its inverse. The host is exclusive until handback.
   Only slot descriptors move. The object and its children stay allocated. */
static inline ac_cell *ac_lend_slot(ac_cell *p, ac_value index, uint64_t stride, uint64_t alignment) {
    ac_check_buffer(p, stride, alignment);
    ac_cell *item = ac_slot_at(p, index)->r;
    if (!item) ac_fail("BUFFER");
    --p->length;
    if (index.bits != p->length) p->items[index.bits] = p->items[p->length];
    return item;
}

static inline void ac_return_slot(ac_cell *p, ac_value index, ac_cell *item,
                                  uint64_t stride, uint64_t alignment) {
    ac_check_buffer(p, stride, alignment);
    if (!item || !p->items || p->dense_stride || p->length >= p->capacity ||
        p->length >= p->value.bits / stride || index.neg || index.bits > p->length) ac_fail("BUFFER");
    if (index.bits != p->length) {
        if (!p->items[index.bits].r) ac_fail("BUFFER");
        p->items[p->length] = p->items[index.bits];
    }
    p->items[index.bits] = (ac_slot){.r = item};
    ++p->length;
}

/* Use character addresses and memcpy, including for unaligned packed fields.
   The emitter supplies a constant stride and offsets from the checked layout. */
static inline unsigned char *ac_dense_push(ac_cell *p, uint64_t stride, uint64_t alignment) {
    ac_check_buffer(p, stride, alignment);
    if (stride > 32 || (p->items && p->dense_stride != stride)) ac_fail("BUFFER");
    if (p->length == p->value.bits / stride) ac_fail("BOUNDS");
    if (p->length == SIZE_MAX) ac_fail("OOM");
    p->dense_stride = (size_t)stride;
    ac_ensure_space(p, p->length + 1, p->dense_stride, p->value.bits / stride);
    return (unsigned char *)p->items + p->length++ * p->dense_stride;
}

static inline const unsigned char *ac_dense_take(ac_cell *p, uint64_t stride, uint64_t alignment) {
    ac_check_buffer(p, stride, alignment);
    if (!p->length) ac_fail("BOUNDS");
    if (p->dense_stride != stride) ac_fail("BUFFER");
    return (const unsigned char *)p->items + --p->length * p->dense_stride;
}

static inline unsigned char *ac_dense_at(const ac_cell *p, ac_value index,
                                         uint64_t stride, uint64_t alignment) {
    ac_check_buffer(p, stride, alignment);
    if (index.neg || index.bits >= p->length) ac_fail("BOUNDS");
    if (p->dense_stride != stride) ac_fail("BUFFER");
    return (unsigned char *)p->items + (size_t)index.bits * p->dense_stride;
}

static inline void ac_swap_last(ac_cell *p, ac_value index, uint64_t stride, uint64_t alignment) {
    ac_check_buffer(p, stride, alignment);
    if (index.neg || index.bits >= p->length) ac_fail("BOUNDS");
    if (p->dense_stride) {
        if (p->dense_stride != stride || stride > 32) ac_fail("BUFFER");
        if (index.bits == p->length - 1) return;
        unsigned char tmp[32];
        unsigned char *a = (unsigned char *)p->items + index.bits * p->dense_stride;
        unsigned char *b = (unsigned char *)p->items + (p->length - 1) * p->dense_stride;
        memcpy(tmp, a, p->dense_stride);
        memcpy(a, b, p->dense_stride);
        memcpy(b, tmp, p->dense_stride);
        return;
    }
    ac_slot tmp = p->items[index.bits];
    p->items[index.bits] = p->items[p->length - 1];
    p->items[p->length - 1] = tmp;
}

static inline size_t ac_element_index(const ac_cell *p, ac_value index,
                                      uint64_t stride, uint64_t alignment) {
    ac_check_buffer(p, stride, alignment);
    if (index.neg || index.bits >= p->length) ac_fail("BOUNDS");
    if (p->dense_stride) ac_fail("BUFFER");
    if (p->items[index.bits].r) ac_fail("COPY");
    return (size_t)index.bits;
}

static inline ac_value ac_element(const ac_cell *p, ac_value index,
                                  uint64_t stride, uint64_t alignment) {
    size_t i = ac_element_index(p, index, stride, alignment);
    return ac_copy(p->items[i].v);
}

static inline void ac_set_element(ac_cell *p, ac_value index, ac_value v,
                                  uint64_t stride, uint64_t alignment) {
    size_t i = ac_element_index(p, index, stride, alignment);
    ac_drop(p->items[i].v);
    p->items[i].v = ac_vector_value(v);
}

static inline void ac_relocate(ac_cell *src, ac_cell *dst, uint64_t stride, uint64_t alignment) {
    ac_check_buffer(src, stride, alignment);
    ac_check_buffer(dst, stride, alignment);
    if (dst->length || dst->value.bits <= src->value.bits ||
        dst->value.alignment < src->value.alignment) ac_fail("BUFFER");
    free(dst->items);
    dst->items = src->items;
    dst->dense_stride = src->dense_stride;
    dst->capacity = src->capacity;
    dst->length = src->length;
    src->items = NULL;
    src->dense_stride = 0;
    src->capacity = src->length = 0;
}
