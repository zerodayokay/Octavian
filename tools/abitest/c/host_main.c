/* host_main.c: freestanding Win32 C11 host harness for testing octavianjs.dll AND octavianjs_static.lib
   with zero MSVC/CRT runtime dependency (O14). Compiled & linked by oct_abitest.exe alongside abitest.c. */

#include "../../../engine/capi/octavian.h"

extern int32_t abitest_main(void);
extern int32_t abitest_race_worker(int32_t role);
extern int32_t abitest_fail_line(int32_t idx);

/* Minimal Win32 kernel32.dll declarations (no <windows.h> required). */
typedef void *win_handle;
typedef uint32_t (__stdcall *win_thread_fn)(void *);

__declspec(dllimport) win_handle __stdcall CreateThread(
    void *sec,
    size_t stack_size,
    win_thread_fn start_addr,
    void *param,
    uint32_t flags,
    uint32_t *out_tid
);
__declspec(dllimport) uint32_t __stdcall WaitForMultipleObjects(
    uint32_t count,
    const win_handle *handles,
    int32_t wait_all,
    uint32_t timeout_ms
);
__declspec(dllimport) int32_t __stdcall CloseHandle(win_handle h);
__declspec(dllimport) win_handle __stdcall GetStdHandle(uint32_t which);
__declspec(dllimport) int32_t __stdcall WriteFile(
    win_handle h,
    const void *buf,
    uint32_t nbytes,
    uint32_t *written,
    void *overlapped
);
__declspec(dllimport) void __stdcall ExitProcess(uint32_t code);

/* Standalone host stubs for checking hooks (host runs against real shipped DLL / static lib). */
uint64_t abitest_checking_slot(void) { return 0; }
uint64_t abitest_stress_gc_bits(void) { return 0; }
uint64_t abitest_stress_evacuate_bits(void) { return 0; }
int32_t abitest_exact_handles(void) { return 0; }
uint32_t abitest_collection_count(void) { return 1; }
int32_t abitest_heap_lost(void) { return 0; }

#ifndef OCT_STATIC
/* Freestanding compiler-generated intrinsic fallbacks for DLL host (octavianjs_static.lib provides its own). */
void *memset(void *dst, int v, size_t n) {
    uint8_t *p = (uint8_t *)dst;
    for (size_t i = 0; i < n; i++) {
        p[i] = (uint8_t)v;
    }
    return dst;
}

void *memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0; i < n; i++) {
        d[i] = s[i];
    }
    return dst;
}

int memcmp(const void *a, const void *b, size_t n) {
    const uint8_t *pa = (const uint8_t *)a;
    const uint8_t *pb = (const uint8_t *)b;
    for (size_t i = 0; i < n; i++) {
        if (pa[i] != pb[i]) {
            return (int)pa[i] - (int)pb[i];
        }
    }
    return 0;
}

/* Required by Clang/LLVM when floating-point types appear in freestanding Windows PE binaries. */
int _fltused = 0;
#endif

typedef struct {
    int32_t role;
    int32_t res;
} race_thread_arg;

static uint32_t __stdcall win_race_entry(void *raw) {
    race_thread_arg *a = (race_thread_arg *)raw;
    a->res = abitest_race_worker(a->role);
    return 0;
}

int32_t abitest_run_race(void) {
    race_thread_arg a0 = { .role = 0, .res = 1 };
    race_thread_arg a1 = { .role = 1, .res = 1 };
    win_handle hs[2];
    hs[0] = CreateThread(NULL, 1024 * 1024, win_race_entry, &a0, 0, NULL);
    hs[1] = CreateThread(NULL, 1024 * 1024, win_race_entry, &a1, 0, NULL);
    if (hs[0] == NULL || hs[1] == NULL) {
        if (hs[0] != NULL) CloseHandle(hs[0]);
        if (hs[1] != NULL) CloseHandle(hs[1]);
        return 1;
    }
    (void)WaitForMultipleObjects(2, hs, 1, 0xFFFFFFFFU);
    CloseHandle(hs[0]);
    CloseHandle(hs[1]);
    return a0.res + a1.res;
}

static void host_write_str(win_handle h, const char *s) {
    uint32_t n = 0;
    while (s[n] != '\0') n++;
    uint32_t w = 0;
    (void)WriteFile(h, s, n, &w, NULL);
}

static void host_write_i32(win_handle h, int32_t v) {
    char tmp[16];
    int pos = 0;
    uint32_t u = (v < 0) ? (uint32_t)(-v) : (uint32_t)v;
    if (v < 0) {
        host_write_str(h, "-");
    }
    if (u == 0) {
        tmp[pos++] = '0';
    } else {
        while (u > 0 && pos < 15) {
            tmp[pos++] = (char)('0' + (u % 10));
            u /= 10;
        }
    }
    char out[16];
    for (int i = 0; i < pos; i++) {
        out[i] = tmp[pos - 1 - i];
    }
    uint32_t w = 0;
    (void)WriteFile(h, out, (uint32_t)pos, &w, NULL);
}

void __stdcall abitest_entry(void) {
    win_handle h_err = GetStdHandle(0xFFFFFFF4U); /* STD_ERROR_HANDLE */
    win_handle h_out = GetStdHandle(0xFFFFFFF5U); /* STD_OUTPUT_HANDLE */
    if (oct_mk_start(NULL) != 0) {
        host_write_str(h_err, "oct_mk_start failed\n");
        ExitProcess(2);
    }
    int32_t failed = abitest_main();
    (void)oct_mk_stop();
    if (failed != 0) {
        host_write_str(h_err, "standalone abitest failed checks: ");
        host_write_i32(h_err, failed);
        host_write_str(h_err, "\n");
        for (int32_t i = 0; i < 128; i++) {
            int32_t ln = abitest_fail_line(i);
            if (ln == 0) break;
            host_write_str(h_err, "  fail code: ");
            host_write_i32(h_err, ln);
            host_write_str(h_err, "\n");
        }
        ExitProcess(1);
    }
    host_write_str(h_out, "standalone abitest ok\n");
    ExitProcess(0);
}
