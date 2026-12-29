#include "hosted.h"
#include "hosted.h"
#include <assert.h>
#include <stdio.h>
#include <threads.h>

static int sensor, opens, closes;
void *accord_host_open_sensor(void) {
    ++opens;
    sensor = 73;
    return &sensor;
}
int32_t accord_host_read_sensor(void *p) {
    assert(p == &sensor);
    return sensor;
}
void accord_host_close_sensor(void *p) {
    assert(p == &sensor && sensor == 73);
    ++closes;
    sensor = 0;
}
accord_record_Packet accord_host_convert(accord_record_Packet p) {
    assert(p.tag == 9 && p.data[0] == INT32_MIN && p.data[1] == 73);
    p.data[1] = 42;
    return p;
}
int32_t accord_host_twice(int32_t (*step)(void *, int32_t), void *env, int32_t x) {
    return step(env, step(env, x));
}

/* Hold both C callers here while they still own outstanding task handles. */
static mtx_t lock;
static cnd_t both;
static int arrivals;
static int32_t *alias;
int32_t accord_host_gate(void) {
    if (alias) return read_number(alias);
    int32_t separate = 7;
    assert(read_number(&separate) == 7);
    struct timespec limit;
    assert(timespec_get(&limit, TIME_UTC) == TIME_UTC);
    limit.tv_sec += 5;
    assert(mtx_lock(&lock) == thrd_success);
    ++arrivals;
    assert(cnd_broadcast(&both) == thrd_success);
    while (arrivals < 2)
        assert(cnd_timedwait(&both, &lock, &limit) == thrd_success);
    assert(mtx_unlock(&lock) == thrd_success);
    return 1;
}

static int call(void *n) {
    return parallel(n);
}

int main(int argc, char **argv) {
    int32_t a = 5, b = 8;
    if (argc == 2 && argv[1][0] == 'a') {
        alias = &a;
        return parallel(&a);
    }
    assert(mtx_init(&lock, mtx_plain) == thrd_success);
    assert(cnd_init(&both) == thrd_success);
    thrd_t other;
    assert(thrd_create(&other, call, &a) == thrd_success);
    assert(call(&b) == 43);
    int answer;
    assert(thrd_join(other, &answer) == thrd_success);
    assert(answer == 43 && a == 42 && b == 42 && arrivals == 2);
    cnd_destroy(&both);
    mtx_destroy(&lock);
    assert(play() == 42 && legacy(41) == 42);
    assert(sample() == 73 && opens == 1 && closes == 1);
    accord_record_Packet p = {9, {INT32_MIN, 73}};
    accord_record_Packet converted = roundtrip(p);
    assert(converted.tag == 9 && converted.data[0] == INT32_MIN);
    assert(converted.data[1] == 42 && p.data[1] == 73);
    puts("PASS hosted");
    return 0;
}
