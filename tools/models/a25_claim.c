// Why: The agent may resume only after a helper has released its parked scan.
// What: The idle-to-running transition and one slot claim in agents/slot.mk.
// How: Both threads compete for the same idle word. The agent retries once
// after the single possible scan. Plain payload accesses check ordering.
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

enum { IDLE = 2, RUNNING = 3, TERMINATING = 5, CLAIMED = 1 << 8 };
static _Atomic uint32_t state = IDLE;
static int payload;

static void *scan(void *unused) {
    (void)unused;
    uint32_t expected = IDLE;
    if (atomic_compare_exchange_strong_explicit(&state, &expected, IDLE | CLAIMED,
                                                memory_order_acq_rel, memory_order_acquire)) {
        assert(payload == 0);
        payload = 1;
        atomic_fetch_and_explicit(&state, ~CLAIMED, memory_order_acq_rel);
    }
    return NULL;
}

static void *resume(void *unused) {
    (void)unused;
    uint32_t expected = IDLE;
    if (!atomic_compare_exchange_strong_explicit(&state, &expected, RUNNING,
                                                 memory_order_acq_rel, memory_order_acquire)) {
        assert(expected == (IDLE | CLAIMED));
        while ((atomic_load_explicit(&state, memory_order_acquire) & CLAIMED) != 0) {}
        expected = IDLE;
        assert(atomic_compare_exchange_strong_explicit(&state, &expected, RUNNING,
                                                       memory_order_acq_rel, memory_order_acquire));
        assert(payload == 1);
    }
    payload = 2;
    expected = RUNNING;
    assert(atomic_compare_exchange_strong_explicit(&state, &expected, TERMINATING,
                                                   memory_order_acq_rel, memory_order_acquire));
    return NULL;
}

int main(void) {
    pthread_t a, b;
    pthread_create(&a, NULL, scan, NULL);
    pthread_create(&b, NULL, resume, NULL);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(atomic_load(&state) == TERMINATING);
    assert(payload == 2);
    return 0;
}
