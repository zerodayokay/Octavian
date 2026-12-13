// Why: An old handle can race with teardown and reuse of the same agent slot.
// What: AgentGate.TryAcquireUser, CloseUsers and Claim in trusted/agent_block.mk.
// How: A reader may see the same count twice with a new occupant. Check the
// signifier after a successful increment before using the protected block.
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

#define CLOSED (UINT64_C(1) << 63)
#define OLD UINT64_C(1)
#define NEXT UINT64_C(2)

static _Atomic uint64_t users, sig = OLD;
static int occupant = OLD;

static void *reader(void *unused) {
    (void)unused;
    uint64_t count = atomic_load_explicit(&users, memory_order_acquire);
    if (count & CLOSED) return NULL;
    if (atomic_load_explicit(&sig, memory_order_acquire) != OLD) return NULL;
    if (atomic_compare_exchange_strong_explicit(&users, &count, count + 1,
                                                memory_order_acq_rel, memory_order_acquire)) {
        if (atomic_load_explicit(&sig, memory_order_acquire) == OLD) {
            assert(occupant == OLD);
        }
        atomic_fetch_sub_explicit(&users, 1, memory_order_release);
    }
    return NULL;
}

static void *replace(void *unused) {
    (void)unused;
    atomic_fetch_or_explicit(&users, CLOSED, memory_order_acq_rel);
    while ((atomic_load_explicit(&users, memory_order_acquire) & ~CLOSED) != 0) {}
    atomic_store_explicit(&sig, 0, memory_order_release);
    occupant = NEXT;
    atomic_fetch_and_explicit(&users, ~CLOSED, memory_order_release);
    atomic_store_explicit(&sig, NEXT, memory_order_release);
    return NULL;
}

int main(void) {
    pthread_t a, b;
    pthread_create(&a, NULL, reader, NULL);
    pthread_create(&b, NULL, replace, NULL);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(atomic_load(&users) == 0);
    assert(atomic_load(&sig) == NEXT);
    return 0;
}
