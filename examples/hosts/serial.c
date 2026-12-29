/* The environment is borrowed for the duration of this synchronous call. */
int32_t accord_host_twice(int32_t (*step)(void *, int32_t), void *env, int32_t x) {
    fputs("twice\n", stderr);
    if (!step) exit(EXIT_FAILURE);
    int32_t first = step(env, x);
    return step(env, first);
}
