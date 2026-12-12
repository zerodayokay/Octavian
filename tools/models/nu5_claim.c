// Why: Two helpers reaching the same nursery cell must see one initialized copy.
// What: The header claim and forwarding protocol from engine/heap/halo/claim.mk.
// How: Claim the low word with a CAS. Publish the index and forwarded bit in one
// release store. A reader that sees the new index must also see the payload.
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

#define SHAPE 7u
#define FIRST_INDEX 100u
#define GC_SHIFT 40u
#define FORWARDED (UINT64_C(0x08) << GC_SHIFT)
#define SHAPE_MASK UINT64_C(0xffffffff)
#define PAYLOAD 425u

static _Atomic uint64_t word0 = SHAPE;
static _Atomic int copies = 0;
static uint32_t result[2];
static uint32_t payload[2];

static void *helper(void *arg) {
    int me = (int)(intptr_t)arg;
    uint32_t new_index = FIRST_INDEX + (uint32_t)me;
    uint64_t seen = atomic_load_explicit(&word0, memory_order_acquire);
    if (!(seen & FORWARDED) && (seen & SHAPE_MASK) != 0 &&
        atomic_compare_exchange_strong_explicit(&word0, &seen, seen & ~SHAPE_MASK,
                                                memory_order_acq_rel, memory_order_acquire)) {
        atomic_fetch_add_explicit(&copies, 1, memory_order_relaxed);
        payload[me] = PAYLOAD;
        atomic_store_explicit(&word0, (seen & ~SHAPE_MASK) | FORWARDED | new_index, memory_order_release);
        result[me] = new_index;
        return NULL;
    }
    uint64_t published;
    do {
        published = atomic_load_explicit(&word0, memory_order_acquire);
    } while (!(published & FORWARDED));
    uint32_t index = (uint32_t)(published & SHAPE_MASK);
    assert(index >= FIRST_INDEX && index < FIRST_INDEX + 2);
    assert(payload[index - FIRST_INDEX] == PAYLOAD);
    result[me] = index;
    return NULL;
}

int main(void) {
    pthread_t t[2];
    for (int i = 0; i < 2; i++) pthread_create(&t[i], NULL, helper, (void *)(intptr_t)i);
    for (int i = 0; i < 2; i++) pthread_join(t[i], NULL);
    assert(atomic_load(&copies) == 1);
    assert(result[0] == result[1] && result[0] >= FIRST_INDEX);
    return 0;
}
