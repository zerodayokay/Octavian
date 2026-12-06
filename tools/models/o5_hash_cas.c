// 01-values-objects.md O5: the identity hash, written once into word 1 of the overflow store by a 4-byte
// compare-and-swap from 0. Two agents hash one public object at once. GenMC under RC11 (L2-26; HV3).
// Checked: both see the same nonzero hash, the winner's, and a loser never overwrites it.
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

static _Atomic uint32_t word1 = 0; // 0: no hash yet (O5: the generator never yields 0 in the low 16 bits)
static uint32_t seen[2];

static void *hash(void *arg) {
    int me = (int)(intptr_t)arg;
    uint32_t mine = 0x1001u + (uint32_t)me; // each agent's generator draws its own
    uint32_t cur = atomic_load_explicit(&word1, memory_order_acquire);
    if (cur == 0) {
        uint32_t expected = 0;
        if (atomic_compare_exchange_strong_explicit(&word1, &expected, mine, memory_order_acq_rel,
                                                    memory_order_acquire)) {
            cur = mine;
        } else {
            cur = expected;
        }
    }
    seen[me] = cur;
    return NULL;
}

int main(void) {
    pthread_t t[2];
    for (int i = 0; i < 2; i++) pthread_create(&t[i], NULL, hash, (void *)(intptr_t)i);
    for (int i = 0; i < 2; i++) pthread_join(t[i], NULL);
    assert(seen[0] != 0 && seen[0] == seen[1] && seen[0] == atomic_load(&word1));
    return 0;
}
