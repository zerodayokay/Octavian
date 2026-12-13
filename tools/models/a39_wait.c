// Why: A notification racing an Atomics.wait must not leave a queued sleeper.
// What: The bucket-locked value check and AgentSlot wait word for one ticket.
// How: Serialize the last load with queue publication. A notify that gets the
// bucket first must make the waiter observe the changed value instead.
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

#define TICKET (UINT64_C(1) << 32)
#define WAITING (TICKET | 1)
#define NOTIFIED (TICKET | 2)
static pthread_mutex_t bucket = PTHREAD_MUTEX_INITIALIZER;
static _Atomic uint64_t status;
static _Atomic uint32_t value;
static int queued, different;

static void *waiter(void *unused) {
    (void)unused;
    atomic_store_explicit(&status, WAITING, memory_order_release);
    pthread_mutex_lock(&bucket);
    different = atomic_load(&value) != 0;
    if (!different) queued = 1;
    pthread_mutex_unlock(&bucket);
    return NULL;
}

static void *notifier(void *unused) {
    (void)unused;
    atomic_store(&value, 1);
    pthread_mutex_lock(&bucket);
    int wake = queued;
    queued = 0;
    pthread_mutex_unlock(&bucket);
    if (wake) {
        uint64_t expected = WAITING;
        assert(atomic_compare_exchange_strong_explicit(&status, &expected, NOTIFIED,
                                                       memory_order_acq_rel, memory_order_acquire));
    }
    return NULL;
}

int main(void) {
    pthread_t a, b;
    pthread_create(&a, NULL, waiter, NULL);
    pthread_create(&b, NULL, notifier, NULL);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(!queued);
    assert(different || atomic_load_explicit(&status, memory_order_acquire) == NOTIFIED);
    return 0;
}
