// 02-heap.md NU5: two scavenge helpers race to claim and copy one nursery cell. GenMC under RC11 (L2-26; HV3).
// 1. read the shape id S (acquire); if `forwarded` is set, read the new index and stop; else CAS the shape id S -> 0.
// 2. the winner copies, writes the new index into the shape-id field, then sets `forwarded` by a release fetch-or.
// 3. a loser, or a helper that read 0, spins until it reads `forwarded` (acquire), then reads the index.
// Checked: exactly one helper copies, and both end with the winner's new index.
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

#define SHAPE 7u
#define FORWARDED 0x40u

static _Atomic uint32_t shape_id = SHAPE; // the shape-id field: S, 0 while being copied, then the new index
static _Atomic uint8_t gc = 0;            // the gc byte, `forwarded` among its bits
static _Atomic int copies = 0;
static uint32_t result[2];

static void *helper(void *arg) {
    int me = (int)(intptr_t)arg;
    uint32_t new_index = 100u + (uint32_t)me; // each helper's own to-space block
    uint32_t s = atomic_load_explicit(&shape_id, memory_order_acquire);
    if ((atomic_load_explicit(&gc, memory_order_acquire) & FORWARDED) == 0 && s != 0 &&
        atomic_compare_exchange_strong_explicit(&shape_id, &s, 0, memory_order_acq_rel, memory_order_acquire)) {
        atomic_fetch_add_explicit(&copies, 1, memory_order_relaxed);
        atomic_store_explicit(&shape_id, new_index, memory_order_relaxed);
        atomic_fetch_or_explicit(&gc, FORWARDED, memory_order_release);
        result[me] = new_index;
        return NULL;
    }
    while ((atomic_load_explicit(&gc, memory_order_acquire) & FORWARDED) == 0) {
    }
    result[me] = atomic_load_explicit(&shape_id, memory_order_relaxed);
    return NULL;
}

int main(void) {
    pthread_t t[2];
    for (int i = 0; i < 2; i++) pthread_create(&t[i], NULL, helper, (void *)(intptr_t)i);
    for (int i = 0; i < 2; i++) pthread_join(t[i], NULL);
    assert(atomic_load(&copies) == 1);
    assert(result[0] == result[1] && result[0] >= 100u);
    return 0;
}
