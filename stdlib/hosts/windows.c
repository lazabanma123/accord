/* Trusted Win64 adapter for std.platform.net, std.platform.dir and std.platform.time. All calls run on the owner
   thread. Lean's toolchain shadows <windows.h> with a two-function stub. */
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <../um/windows.h>
#include <winsock2.h>
#include <stdint.h>
#include <stdlib.h>
#include <wchar.h>
#pragma comment(lib, "ws2_32.lib")

uint64_t accord_host_time_monotonic_ms(void) { return GetTickCount64(); }

enum { AC_NET_TIMEOUT = -2, AC_NET_ERROR = -3, AC_NET_BLOCK = 4096, AC_UDP_MAX = 65507 };

typedef struct { SOCKET fd; } ac_endpoint;
typedef struct {
    ac_endpoint endpoint;
    int pos, end, pending, finished;
    unsigned char rx[AC_NET_BLOCK], tx[AC_NET_BLOCK];
} ac_stream;
typedef struct {
    ac_endpoint endpoint;
    struct sockaddr_in sender;
    int length, pending, can_reply;
    unsigned char rx[AC_UDP_MAX], tx[AC_UDP_MAX];
} ac_datagram;

/* FFI handles are non-null even on failure. Sentinels are never modified.
   Every live handle, including an accepted stream, owns one WSA reference. */
static ac_endpoint ac_net_failed = { INVALID_SOCKET }, ac_net_timed_out = { INVALID_SOCKET };

static ac_endpoint *ac_net_new(size_t size) {
    WSADATA data;
    ac_endpoint *p = calloc(1, size);
    if (!p) return NULL;
    if (WSAStartup(MAKEWORD(2,2), &data)) { free(p); return NULL; }
    p->fd = INVALID_SOCKET;
    return p;
}

static void ac_net_drop(ac_endpoint *p) {
    if (p == &ac_net_failed || p == &ac_net_timed_out) return;
    if (p->fd != INVALID_SOCKET && closesocket(p->fd)) fputs("net: closesocket failed\n", stderr);
    if (WSACleanup()) fputs("net: WSACleanup failed\n", stderr);
    free(p);
}
void accord_host_net_stop(void *p) { ac_net_drop(p); }
void accord_host_net_close(void *p) { ac_net_drop(p); }
void accord_host_net_udp_close(void *p) { ac_net_drop(p); }

static struct sockaddr_in ac_loopback(int port) {
    struct sockaddr_in addr = {0};
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = htons((u_short)port);
    return addr;
}

static int ac_nonblocking(SOCKET s) {
    u_long mode = 1;
    return s != INVALID_SOCKET && ioctlsocket(s, FIONBIO, &mode) == 0;
}

static void *ac_net_bind(int udp) {
    ac_endpoint *p = ac_net_new(udp ? sizeof(ac_datagram) : sizeof(ac_endpoint));
    if (!p) return &ac_net_failed;
    p->fd = socket(AF_INET, udp ? SOCK_DGRAM : SOCK_STREAM, 0);
    struct sockaddr_in addr = ac_loopback(0);
    if (!ac_nonblocking(p->fd) || bind(p->fd, (struct sockaddr *)&addr, sizeof addr) ||
        (!udp && listen(p->fd, SOMAXCONN))) {
        ac_net_drop(p);
        return &ac_net_failed;
    }
    return p;
}

static int32_t ac_net_port(const ac_endpoint *p) {
    struct sockaddr_in addr;
    int n = sizeof addr;
    if (p->fd == INVALID_SOCKET || getsockname(p->fd, (struct sockaddr *)&addr, &n)) return -1;
    return ntohs(addr.sin_port);
}

void *accord_host_net_listen(void) { return ac_net_bind(0); }
void *accord_host_net_udp(void) { return ac_net_bind(1); }
int32_t accord_host_net_port(void *p) { return ac_net_port(p); }
int32_t accord_host_net_udp_port(void *p) { return ac_net_port(p); }

static int ac_net_wait(SOCKET s, int writing, int ms) {
    if (s == INVALID_SOCKET || ms < 0) return AC_NET_ERROR;
    struct timeval timeout = { ms / 1000, (ms % 1000) * 1000 };
    fd_set ready, errors;
    FD_ZERO(&ready);
    FD_SET(s, &ready);
    errors = ready;
    int n = select(0, writing ? NULL : &ready, writing ? &ready : NULL, &errors, &timeout);
    if (n < 0 || FD_ISSET(s, &errors)) return AC_NET_ERROR;
    return n ? 0 : AC_NET_TIMEOUT;
}

void *accord_host_net_accept(void *raw, int32_t ms) {
    ac_endpoint *listener = raw;
    int status = ac_net_wait(listener->fd, 0, ms);
    if (status) return status == AC_NET_TIMEOUT ? &ac_net_timed_out : &ac_net_failed;
    ac_endpoint *p = ac_net_new(sizeof(ac_stream));
    if (!p) return &ac_net_failed;
    p->fd = accept(listener->fd, NULL, NULL);
    if (ac_nonblocking(p->fd)) return p;
    ac_net_drop(p);
    return &ac_net_failed;
}

void *accord_host_net_connect(int32_t port, int32_t ms) {
    if (port < 1 || port > 65535 || ms < 0) return &ac_net_failed;
    ac_endpoint *p = ac_net_new(sizeof(ac_stream));
    if (!p) return &ac_net_failed;
    struct sockaddr_in addr = ac_loopback(port);
    p->fd = socket(AF_INET, SOCK_STREAM, 0);
    int status = AC_NET_ERROR;
    if (ac_nonblocking(p->fd)) {
        if (!connect(p->fd, (struct sockaddr *)&addr, sizeof addr)) return p;
        if (WSAGetLastError() == WSAEWOULDBLOCK) {
            status = ac_net_wait(p->fd, 1, ms);
            int error = 0, len = sizeof error;
            if (!status && !getsockopt(p->fd, SOL_SOCKET, SO_ERROR, (char *)&error, &len) && !error)
                return p;
        }
    }
    ac_net_drop(p);
    return status == AC_NET_TIMEOUT ? &ac_net_timed_out : &ac_net_failed;
}

int32_t accord_host_net_status(void *p) {
    if (p == &ac_net_timed_out) return AC_NET_TIMEOUT;
    return p == &ac_net_failed ? AC_NET_ERROR : 0;
}

int32_t accord_host_net_read(void *raw, int32_t ms) {
    if (accord_host_net_status(raw) || ms < 0) return AC_NET_ERROR;
    ac_stream *p = raw;
    if (p->pos == p->end) {
        int status = ac_net_wait(p->endpoint.fd, 0, ms);
        if (status) return status;
        int n = recv(p->endpoint.fd, (char *)p->rx, sizeof p->rx, 0);
        if (n <= 0) return n ? AC_NET_ERROR : -1;
        p->pos = 0;
        p->end = n;
    }
    return p->rx[p->pos++];
}

/* One deadline per block. A partial send followed by failure must not
   leave a replayable prefix, so permanently disable this write side. */
int32_t accord_host_net_flush(void *raw) {
    if (accord_host_net_status(raw)) return AC_NET_ERROR;
    ac_stream *p = raw;
    if (p->finished) return AC_NET_ERROR;
    ULONGLONG start = GetTickCount64();
    int sent = 0;
    while (sent < p->pending) {
        ULONGLONG elapsed = GetTickCount64() - start;
        if (elapsed >= 3000 || ac_net_wait(p->endpoint.fd, 1, 3000 - (int)elapsed)) goto fail;
        int n = send(p->endpoint.fd, (char *)p->tx + sent, p->pending - sent, 0);
        if (n <= 0) goto fail;
        sent += n;
    }
    p->pending = 0;
    return 0;
fail:
    p->finished = 1;
    return AC_NET_ERROR;
}

int32_t accord_host_net_write(void *raw, uint8_t b) {
    if (accord_host_net_status(raw)) return AC_NET_ERROR;
    ac_stream *p = raw;
    if (p->finished || (p->pending == AC_NET_BLOCK && accord_host_net_flush(p))) return AC_NET_ERROR;
    p->tx[p->pending++] = b;
    return 0;
}

int32_t accord_host_net_finish(void *raw) {
    if (accord_host_net_flush(raw)) return AC_NET_ERROR;
    ac_stream *p = raw;
    p->finished = 1;
    return shutdown(p->endpoint.fd, SD_SEND) ? AC_NET_ERROR : 0;
}

int32_t accord_host_net_udp_receive(void *raw, int32_t ms) {
    if (raw == &ac_net_failed) return AC_NET_ERROR;
    ac_datagram *p = raw;
    p->length = p->pending = p->can_reply = 0;
    int status = ac_net_wait(p->endpoint.fd, 0, ms);
    if (status) return status;
    int len = sizeof p->sender;
    int n = recvfrom(p->endpoint.fd, (char *)p->rx, sizeof p->rx, 0, (struct sockaddr *)&p->sender, &len);
    if (n < 0 || p->sender.sin_family != AF_INET || p->sender.sin_addr.s_addr != htonl(INADDR_LOOPBACK))
        return AC_NET_ERROR;
    p->can_reply = 1;
    p->length = n;
    return n;
}

int32_t accord_host_net_udp_byte(void *raw, size_t index) {
    if (raw == &ac_net_failed) return -1;
    ac_datagram *p = raw;
    return index < (size_t)p->length ? p->rx[index] : -1;
}

int32_t accord_host_net_udp_put(void *raw, uint8_t b) {
    if (raw == &ac_net_failed) return AC_NET_ERROR;
    ac_datagram *p = raw;
    if (!p->can_reply) return AC_NET_ERROR;
    if (p->pending == AC_UDP_MAX) { p->can_reply = 0; return AC_NET_ERROR; }
    p->tx[p->pending++] = b;
    return 0;
}

int32_t accord_host_net_udp_reply(void *raw) {
    if (raw == &ac_net_failed) return AC_NET_ERROR;
    ac_datagram *p = raw;
    if (!p->can_reply) return AC_NET_ERROR;
    p->can_reply = 0;
    int n = sendto(p->endpoint.fd, (char *)p->tx, p->pending, 0,
                   (const struct sockaddr *)&p->sender, sizeof p->sender);
    return n == p->pending ? 0 : AC_NET_ERROR;
}

/* A cursor owns its path, first FindFirstFileW result and search handle.
   The root and entries must be ordinary files/directories on a stable tree. */
enum ac_dir_state { AC_PATH, AC_FIRST, AC_CURRENT, AC_END, AC_ERROR };
typedef struct {
    HANDLE find;
    WIN32_FIND_DATAW entry;
    enum ac_dir_state state;
    size_t length, width;
    char path[8192], name[4 * MAX_PATH];
} ac_cursor;
static ac_cursor ac_dir_failed = { .state = AC_ERROR };

void *accord_host_dir_cursor(void) {
    ac_cursor *c = calloc(1, sizeof *c);
    if (!c) return &ac_dir_failed;
    c->find = INVALID_HANDLE_VALUE;
    return c;
}

void accord_host_dir_close(void *raw) {
    ac_cursor *c = raw;
    if (c == &ac_dir_failed) return;
    if (c->find != INVALID_HANDLE_VALUE && !FindClose(c->find)) fputs("dir: FindClose failed\n", stderr);
    free(c);
}

int32_t accord_host_dir_push(void *raw, uint8_t byte) {
    ac_cursor *c = raw;
    if (c->state != AC_PATH) return -1;
    if (!byte || byte == '*' || byte == '?' || c->length >= sizeof c->path - 1) {
        c->state = AC_ERROR;  /* never act on a truncated prefix */
        return -1;
    }
    c->path[c->length++] = (char)byte;
    return 0;
}

static int ac_dir_path(ac_cursor *c, wchar_t *path, int capacity) {
    if (c->state != AC_PATH) return 0;
    c->state = AC_ERROR;
    if (!c->length || c->path[0] == '\\' || c->path[0] == '/') return 0;
    for (size_t i = 0; i < c->length; ++i) {
        if (c->path[i] == ':' &&
            (i != 1 || (c->path[2] != '/' && c->path[2] != '\\'))) return 0;
    }
    return MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, c->path, -1, path, capacity);
}

static int ac_dir_ordinary(const wchar_t *path) {
    DWORD flags = GetFileAttributesW(path);
    return flags != INVALID_FILE_ATTRIBUTES && (flags & FILE_ATTRIBUTE_DIRECTORY) &&
           !(flags & (FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_DEVICE));
}

int32_t accord_host_dir_mkdir(void *raw) {
    wchar_t path[8192];
    if (!ac_dir_path(raw, path, 8192)) return -1;
    if (CreateDirectoryW(path, NULL)) return 0;
    return GetLastError() == ERROR_ALREADY_EXISTS && ac_dir_ordinary(path) ? 0 : -1;
}

int32_t accord_host_dir_start(void *raw) {
    ac_cursor *c = raw;
    wchar_t path[8194];
    int n = ac_dir_path(c, path, 8192);
    if (!n || !ac_dir_ordinary(path)) return -1;
    int end = n - 1;
    if (path[end - 1] != L'\\' && path[end - 1] != L'/') path[end++] = L'\\';
    path[end++] = L'*';
    path[end] = 0;
    c->find = FindFirstFileW(path, &c->entry);
    if (c->find == INVALID_HANDLE_VALUE) {
        if (GetLastError() != ERROR_FILE_NOT_FOUND) return -1;
        c->state = AC_END;
    } else c->state = AC_FIRST;
    return 0;
}

int32_t accord_host_dir_advance(void *raw) {
    ac_cursor *c = raw;
    if (c->state == AC_END) return 0;
    if (c->state != AC_FIRST && c->state != AC_CURRENT) return -1;
    for (;;) {
        if (c->state == AC_CURRENT && !FindNextFileW(c->find, &c->entry)) {
            if (GetLastError() != ERROR_NO_MORE_FILES) break;
            c->state = AC_END;
            return 0;
        }
        c->state = AC_CURRENT;
        const wchar_t *name = c->entry.cFileName;
        if (!wcscmp(name, L".") || !wcscmp(name, L"..")) continue;
        DWORD flags = c->entry.dwFileAttributes;
        if (flags & (FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_DEVICE)) break;
        int n = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, name, -1,
                                    c->name, sizeof c->name, NULL, NULL);
        if (n <= 1) break;
        c->width = (size_t)n - 1;
        return (flags & FILE_ATTRIBUTE_DIRECTORY) ? 2 : 1;
    }
    c->state = AC_ERROR;
    return -1;
}

int32_t accord_host_dir_byte(void *raw, size_t index) {
    ac_cursor *c = raw;
    if (c->state != AC_CURRENT || index > c->width) return -2;
    return index == c->width ? -1 : (unsigned char)c->name[index];
}
