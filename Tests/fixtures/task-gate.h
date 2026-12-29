#ifdef _WIN32
long _InterlockedIncrement(volatile long *);
long _InterlockedCompareExchange(volatile long *, long, long);
__declspec(dllimport) unsigned long __stdcall GetCurrentThreadId(void);
__declspec(dllimport) unsigned long long __stdcall GetTickCount64(void);
__declspec(dllimport) void __stdcall Sleep(unsigned long);
static volatile long arrivals;
static unsigned long parent_id;
static void remember_parent(void) { parent_id = GetCurrentThreadId(); }
static void meet(void) {
    if (GetCurrentThreadId() == parent_id) ac_fail("TASK_ON_PARENT");
    unsigned long long start = GetTickCount64();
    _InterlockedIncrement(&arrivals);
    while (_InterlockedCompareExchange(&arrivals, 0, 0) < 2) {
        if (GetTickCount64() - start >= 5000) ac_fail("TASK_SERIAL");
        Sleep(1);
    }
}
#else
#include <time.h>
static pthread_t parent_id;
static void remember_parent(void) { parent_id = pthread_self(); }
static void meet(void) {
    static unsigned arrivals;
    static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
    static pthread_cond_t ready = PTHREAD_COND_INITIALIZER;
    if (pthread_equal(parent_id, pthread_self())) ac_fail("TASK_ON_PARENT");
    struct timespec limit;
    if (!timespec_get(&limit, TIME_UTC)) ac_fail("CLOCK");
    limit.tv_sec += 5;
    pthread_mutex_lock(&lock);
    ++arrivals;
    pthread_cond_broadcast(&ready);
    while (arrivals < 2)
        if (pthread_cond_timedwait(&ready, &lock, &limit)) ac_fail("TASK_SERIAL");
    pthread_mutex_unlock(&lock);
}
#endif
