/* abitest_common.h: freestanding C11 helpers & check macro shared by all abitest sections (O14). */
#ifndef OCT_ABITEST_COMMON_H
#define OCT_ABITEST_COMMON_H

#include "../../../engine/capi/octavian.h"

extern uint64_t abitest_checking_slot(void);
extern uint64_t abitest_stress_gc_bits(void);
extern uint64_t abitest_stress_evacuate_bits(void);
extern int32_t abitest_exact_handles(void);
extern int32_t abitest_run_race(void);
extern uint32_t abitest_collection_count(void);
extern int32_t abitest_heap_lost(void);

static int32_t g_fail_lines[128];
static int32_t g_fail_count = 0;

static void check_at(int32_t *failures, bool ok, int32_t code) {
    if (!ok) {
        (*failures)++;
        int32_t idx = __atomic_fetch_add(&g_fail_count, 1, __ATOMIC_RELAXED);
        if (idx >= 0 && idx < 128) {
            g_fail_lines[idx] = code;
        }
    }
}

#define check(failures, ok) check_at((failures), (ok), __LINE__)
#define check_f(failures, fid, ok) check_at((failures), (ok), ((fid) * 100000) + __LINE__)

static void *oct_memset(void *dst, int v, size_t n) {
    uint8_t *p = (uint8_t *)dst;
    for (size_t i = 0; i < n; i++) {
        p[i] = (uint8_t)v;
    }
    return dst;
}

static void *oct_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0; i < n; i++) {
        d[i] = s[i];
    }
    return dst;
}

static int oct_memcmp(const void *a, const void *b, size_t n) {
    const uint8_t *pa = (const uint8_t *)a;
    const uint8_t *pb = (const uint8_t *)b;
    for (size_t i = 0; i < n; i++) {
        if (pa[i] != pb[i]) {
            return (int)pa[i] - (int)pb[i];
        }
    }
    return 0;
}

static size_t oct_strlen(const char *s) {
    size_t n = 0;
    while (s[n] != '\0') {
        n++;
    }
    return n;
}

static bool oct_mem_contains(const char *hay, size_t hay_len, const char *needle) {
    size_t nlen = oct_strlen(needle);
    if (nlen == 0) {
        return true;
    }
    if (nlen > hay_len) {
        return false;
    }
    for (size_t i = 0; i + nlen <= hay_len; i++) {
        if (oct_memcmp(hay + i, needle, nlen) == 0) {
            return true;
        }
    }
    return false;
}

static double oct_make_nan(void) {
    union {
        uint64_t u;
        double d;
    } pun;
    pun.u = 0x7FF8000000000000ULL;
    return pun.d;
}

static double oct_make_neg_zero(void) {
    union {
        uint64_t u;
        double d;
    } pun;
    pun.u = 0x8000000000000000ULL;
    return pun.d;
}

typedef struct {
    uint8_t buf[65536];
    size_t len;
    uint32_t calls;
    bool overflow;
} abi_writer_buf;

static oct_status abi_collect_writer(void *raw_ctx, const void *data, size_t len) {
    abi_writer_buf *w = (abi_writer_buf *)raw_ctx;
    w->calls++;
    if (len == 0) {
        return OCT_OK;
    }
    if (w->len + len > sizeof(w->buf)) {
        w->overflow = true;
        return OCT_OUT_OF_MEMORY;
    }
    oct_memcpy(w->buf + w->len, data, len);
    w->len += len;
    return OCT_OK;
}

#endif /* OCT_ABITEST_COMMON_H */
