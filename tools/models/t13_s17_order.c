// 01-values-objects.md T13 and S17. GenMC under RC11 (L2-26; HV3).
// T13: the breadcrumb table is built in the owning agent, then published by a release store of word 2; a reader that
// acquires word 2 sees the whole table. S17: two agents generalize one field-feedback byte monotonically by fetch-or;
// the result is the join of both, and no generalization is lost.
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

#define CRUMBS 3

static uint32_t table[CRUMBS];
static _Atomic(uint32_t *) word2 = NULL;
static _Atomic uint8_t feedback = 0x01; // int32 so far

static void *build(void *arg) {
    (void)arg;
    for (uint32_t i = 0; i < CRUMBS; i++) table[i] = i * 64u;
    atomic_store_explicit(&word2, table, memory_order_release);
    atomic_fetch_or_explicit(&feedback, 0x02, memory_order_relaxed); // generalized to number
    return NULL;
}

static void *read_crumbs(void *arg) {
    (void)arg;
    uint32_t *t = atomic_load_explicit(&word2, memory_order_acquire);
    if (t != NULL) {
        for (uint32_t i = 0; i < CRUMBS; i++) assert(t[i] == i * 64u);
    }
    atomic_fetch_or_explicit(&feedback, 0x04, memory_order_relaxed); // generalized to object
    uint8_t f = atomic_load_explicit(&feedback, memory_order_relaxed);
    assert((f & 0x05) == 0x05); // its own generalization and the initial state are never lost
    return NULL;
}

int main(void) {
    pthread_t b, r;
    pthread_create(&b, NULL, build, NULL);
    pthread_create(&r, NULL, read_crumbs, NULL);
    pthread_join(b, NULL);
    pthread_join(r, NULL);
    assert(atomic_load(&feedback) == 0x07);
    return 0;
}
