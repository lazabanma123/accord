/* Layouts describe a logical zero-filled interval. Keep the cursor separate
   so neither the size nor the position is truncated to make room for flags. */
static inline int ac_valid(ac_value size, ac_value align) {
    return !size.neg && size.bits && !align.neg && align.bits &&
           !(align.bits & (align.bits - 1));
}

static inline ac_value ac_request(ac_value size, ac_value align) {
    if (!ac_valid(size, align)) ac_fail("LAYOUT");
    size.alignment = align.bits;
    return size;
}

static inline ac_cell *ac_reserve(ac_value *pool, ac_value request) {
    if (pool->alignment < request.alignment || pool->cursor > pool->bits) return NULL;
    uint64_t padding = (0 - pool->cursor) & (request.alignment - 1);
    uint64_t remaining = pool->bits - pool->cursor;
    if (padding > remaining || request.bits > remaining - padding) return NULL;
    ac_cell *child = ac_try_cell();
    if (child) pool->cursor += padding + request.bits;
    return child;
}

static inline ac_value ac_byte(ac_value block, ac_value index) {
    if (block.cursor) ac_fail("ARENA");
    if (index.neg || index.bits >= block.bits) ac_fail("BOUNDS");
    return ac_num(0, 0);
}

static inline ac_value ac_initialize(ac_value block, ac_value value, uint64_t size, uint64_t align) {
    if (block.cursor) ac_fail("ARENA");
    if (block.bits < size || block.alignment < align) ac_fail("LAYOUT");
    return value;
}
