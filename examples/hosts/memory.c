/* Each handle in these examples owns one malloc-allocated int32_t. */
static int32_t *host_value(void *handle) {
    if (!handle) exit(EXIT_FAILURE);
    return handle;
}

int32_t accord_host_read_input(void) {
    fputs("read_input\n", stderr);
    return 42;
}

void *accord_host_audio_open(void) {
    fputs("audio_open\n", stderr);
    int32_t *device = host_value(malloc(sizeof *device));
    *device = 41;
    return device;
}

int32_t accord_host_level(void *device) {
    fputs("level\n", stderr);
    return *host_value(device);
}

void accord_host_set_level(void *device, int32_t level) {
    fputs("set_level\n", stderr);
    *host_value(device) = level;
}

void accord_host_close_device(void *device) {
    fputs("close_device\n", stderr);
    free(host_value(device));
}

/* The moved allocation itself becomes the key. Only unregister frees it. */
void *accord_host_register_buffer(int32_t *buffer) {
    fputs("register_buffer\n", stderr);
    return host_value(buffer);
}

void *accord_host_register(int32_t *buffer) {
    fputs("register\n", stderr);
    return host_value(buffer);
}

int32_t accord_host_read_key(void *key) {
    fputs("read_key\n", stderr);
    return *host_value(key);
}

void accord_host_unregister(void *key) {
    fputs("unregister\n", stderr);
    free(host_value(key));
}

void accord_host_handoff(int32_t *samples) {
    fputs("handoff\n", stderr);
    free(host_value(samples));
}
