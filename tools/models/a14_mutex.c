// Why: A contending locker must either see an unlocked word or get a wake.
// What: The parking-bit handoff in agents/mutex_cond.mk, barging policy.
// How: One owner races one waiter. If the unlock CAS fails, only the waiter
// can have set PARKED. The retry must use the returned value to select a wake.
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

#define LOCKED UINT64_C(1)
#define PARKED UINT64_C(2)

static _Atomic uint64_t word = LOCKED;
static int parked, woken, acquired;
static int data;

static void *owner(void *unused) {
    (void)unused;
    data = 1;
    uint64_t observed = atomic_load(&word);
    if (!atomic_compare_exchange_strong(&word, &observed, 0)) {
        assert(observed == (LOCKED | PARKED));
        assert(atomic_compare_exchange_strong(&word, &observed, 0));
    }
    woken = (observed & PARKED) != 0;
    return NULL;
}

static void *contender(void *unused) {
    (void)unused;
    uint64_t expected = 0;
    if (!atomic_compare_exchange_strong(&word, &expected, LOCKED)) {
        if (atomic_compare_exchange_strong(&word, &expected, LOCKED | PARKED)) {
            parked = 1;
            return NULL;
        }
        assert(expected == 0);
        assert(atomic_compare_exchange_strong(&word, &expected, LOCKED));
    }
    assert(data == 1);
    acquired = 1;
    atomic_store(&word, 0);
    return NULL;
}

int main(void) {
    pthread_t a, b;
    pthread_create(&a, NULL, owner, NULL);
    pthread_create(&b, NULL, contender, NULL);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    assert(parked == woken);
    assert(acquired + parked == 1);
    assert(atomic_load(&word) == 0);
    return 0;
}
