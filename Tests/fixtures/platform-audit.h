/* Prefix only the trusted adapter with these counters. Count successful
   kernel calls rather than release requests or independent allocations in
   the generated runtime. */
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <../um/windows.h>
#include <winsock2.h>
#include <stdlib.h>
#include <stdio.h>

static int allocated, freed, started, stopped, opened, closed, found, ended;
static void report_counts(void) {
    fprintf(stderr, "heap=%d/%d wsa=%d/%d sockets=%d/%d search=%d/%d\n",
            allocated, freed, started, stopped, opened, closed, found, ended);
}

static void *track_alloc(void *p) {
    if (p && ++allocated == 1 && atexit(report_counts)) abort();
    return p;
}
static SOCKET track_socket(SOCKET s) {
    if (s != INVALID_SOCKET) ++opened;
    return s;
}
static HANDLE track_search(HANDLE h) {
    if (h != INVALID_HANDLE_VALUE) ++found;
    return h;
}
static int track_success(int result, int *counter) {
    if (!result) ++*counter;
    return result;
}

#define calloc(n,w) track_alloc(calloc(n,w))
#define free(p) (++freed, free(p))
#define WSAStartup(v,d) track_success(WSAStartup(v,d), &started)
#define WSACleanup() track_success(WSACleanup(), &stopped)
#define socket(family,kind,protocol) track_socket(socket(family,kind,protocol))
#define accept(s,a,n) track_socket(accept(s,a,n))
#define closesocket(s) track_success(closesocket(s), &closed)
#define FindFirstFileW(p,d) track_search(FindFirstFileW(p,d))
#define FindClose(h) (!track_success(!FindClose(h), &ended))
