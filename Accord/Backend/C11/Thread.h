/* Start into a fresh handle and join once before releasing ctx. A failed
   start never runs work. The worker never borrows the handle's address. */
#ifdef _WIN32
/* Lean's clang include tree supplies a partial windows.h. Import only
   these two Kernel32 declarations with their Windows SDK calling convention. */
#include <process.h>
__declspec(dllimport) unsigned long __stdcall WaitForSingleObject(void *, unsigned long);
__declspec(dllimport) int __stdcall CloseHandle(void *);
#else
#include <pthread.h>
#endif

typedef void (*ac_work)(void *);

typedef struct {
#ifdef _WIN32
    void *id;
#else
    pthread_t id;
#endif
    int active;
} ac_thread;

typedef struct {
    ac_work work;
    void *ctx;
} ac_thread_args;

#ifdef _WIN32
#define AC_THREAD_ENTRY unsigned __stdcall
#else
#define AC_THREAD_ENTRY void *
#endif
static inline AC_THREAD_ENTRY ac_thread_entry(void *arg) {
    ac_thread_args a = *(ac_thread_args *)arg;
    free(arg);
    a.work(a.ctx);
    return 0;
}

static inline int ac_thread_start(ac_thread *thread, ac_work work, void *ctx) {
    *thread = (ac_thread){0};
    if (!work) return 0;
    ac_thread_args *args = malloc(sizeof *args);
    if (!args) return 0;
    *args = (ac_thread_args){work, ctx};

    /* The new thread may already have freed args on success. */
#ifdef _WIN32
    thread->id = (void *)_beginthreadex(NULL, 0, ac_thread_entry, args, 0, NULL);
    if (!thread->id) {
#else
    if (pthread_create(&thread->id, NULL, ac_thread_entry, args) != 0) {
#endif
        free(args);
        return 0;
    }
    thread->active = 1;
    return 1;
}

static inline int ac_thread_join(ac_thread *thread) {
    if (!thread->active) return 0;
#ifdef _WIN32
    const unsigned long infinite = 0xffffffffUL, wait_object_0 = 0;
    if (WaitForSingleObject(thread->id, infinite) != wait_object_0) return 0;
    if (!CloseHandle(thread->id)) return 0;
#else
    if (pthread_join(thread->id, NULL) != 0) return 0;
#endif
    thread->active = 0;
    return 1;
}
