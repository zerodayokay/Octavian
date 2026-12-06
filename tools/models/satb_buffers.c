// 02-heap.md BR1 and BR3: the SATB buffer handed from the mutator to the drain, and two drains racing to mark one
// cell. GenMC under RC11 (L2-26; HV3). The mutator appends at its cursor with plain stores (the buffer is the agent's
// own until handed over) and hands the full buffer over by a release store of the full-list head; the drain takes it
// by an acquire load and must see every entry. Two drains fetch-or the same mark bit: exactly one pushes the cell, and
// a drain whose worklist is full sets the block's rescan flag after the mark, so the final pause (which reads after
// both drains joined) finds a marked cell either pushed or flagged.
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

#define ENTRIES 3

static uint32_t buffer[ENTRIES];
static _Atomic(uint32_t *) full_list = NULL;
static _Atomic uint64_t mark_word = 0;
static _Atomic uint32_t rescan = 0;
static _Atomic int pushes = 0;

static void *mutator(void *arg) {
    (void)arg;
    for (uint32_t i = 0; i < ENTRIES; i++) buffer[i] = 10u + i; // BR1's inline append
    atomic_store_explicit(&full_list, buffer, memory_order_release); // BR2 (a)'s flush
    return NULL;
}

static void *drain_buffer(void *arg) {
    (void)arg;
    uint32_t *b;
    while ((b = atomic_load_explicit(&full_list, memory_order_acquire)) == NULL) {
    }
    for (uint32_t i = 0; i < ENTRIES; i++) assert(b[i] == 10u + i);
    return NULL;
}

static void *drain_mark(void *arg) {
    int worklist_full = (int)(intptr_t)arg;
    uint64_t bit = 1u;
    uint64_t old = atomic_fetch_or_explicit(&mark_word, bit, memory_order_acq_rel);
    if ((old & bit) == 0) {
        if (worklist_full) {
            atomic_fetch_or_explicit(&rescan, 1u, memory_order_release);
        } else {
            atomic_fetch_add_explicit(&pushes, 1, memory_order_relaxed);
        }
    }
    return NULL;
}

int main(void) {
    pthread_t m, d, a, b;
    pthread_create(&m, NULL, mutator, NULL);
    pthread_create(&d, NULL, drain_buffer, NULL);
    pthread_create(&a, NULL, drain_mark, (void *)(intptr_t)0);
    pthread_create(&b, NULL, drain_mark, (void *)(intptr_t)1);
    pthread_join(m, NULL);
    pthread_join(d, NULL);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    int p = atomic_load(&pushes);
    assert(p <= 1);
    assert((atomic_load(&mark_word) & 1u) != 0);
    assert(p == 1 || atomic_load(&rescan) != 0);
    return 0;
}
