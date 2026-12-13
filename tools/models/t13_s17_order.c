// Why: An agent may see the published index or new field bits immediately.
// What: Breadcrumb publication and FieldFeedbackCells.Generalize under RC11.
// How: A code lock serializes two generalizations. Invalidate dependents before
// publishing the new bits. An independent reader checks both prerequisites.
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

enum { CRUMBS = 3, STRIDE = 64, INT32_SEEN = 1, DOUBLE_SEEN = 2, OBJECT_SEEN = 4 };
static uint32_t table[CRUMBS];
static _Atomic(uint32_t *) published;
static pthread_mutex_t code = PTHREAD_MUTEX_INITIALIZER;
static _Atomic uint8_t feedback = INT32_SEEN;
static _Atomic uint8_t invalidated;

static void generalize(uint8_t bits) {
    pthread_mutex_lock(&code);
    uint8_t old = atomic_load_explicit(&feedback, memory_order_relaxed);
    atomic_fetch_or_explicit(&invalidated, bits, memory_order_relaxed);
    atomic_store_explicit(&feedback, old | bits, memory_order_release);
    pthread_mutex_unlock(&code);
}

static void *build(void *unused) {
    (void)unused;
    for (uint32_t i = 0; i < CRUMBS; i++) table[i] = i * STRIDE;
    atomic_store_explicit(&published, table, memory_order_release);
    generalize(DOUBLE_SEEN);
    return NULL;
}

static void *write_object(void *unused) {
    (void)unused;
    generalize(OBJECT_SEEN);
    return NULL;
}

static void *read_values(void *unused) {
    (void)unused;
    uint32_t *t = atomic_load_explicit(&published, memory_order_acquire);
    if (t != NULL) {
        for (uint32_t i = 0; i < CRUMBS; i++) assert(t[i] == i * STRIDE);
    }
    uint8_t seen = atomic_load_explicit(&feedback, memory_order_acquire);
    uint8_t broken = atomic_load_explicit(&invalidated, memory_order_relaxed);
    assert((seen & INT32_SEEN) != 0);
    assert((seen & ~INT32_SEEN & ~broken) == 0);
    return NULL;
}

int main(void) {
    pthread_t a, b, r;
    pthread_create(&a, NULL, build, NULL);
    pthread_create(&b, NULL, write_object, NULL);
    pthread_create(&r, NULL, read_values, NULL);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    pthread_join(r, NULL);
    assert(atomic_load(&feedback) == (INT32_SEEN | DOUBLE_SEEN | OBJECT_SEEN));
    return 0;
}
