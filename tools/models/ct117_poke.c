// Why: A pending interrupt must force a poll even when the agent is restoring its limit.
// What: The two-word PokeWords and TakeWords handshake in trusted/agent_block.mk.
// How: Two writers raise distinct bits while the agent consumes pending work.
// Every bit must be taken or remain visible behind the sentinel limit.
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

#define STACK_LIMIT UINT64_C(0x700000001000)
#define POKED UINT64_MAX
enum { TERMINATE = 1, OTHER = 2 };

static _Atomic uint32_t pending;
static _Atomic uint64_t limit = STACK_LIMIT;
static uint32_t taken;

static void *poke(void *arg) {
    atomic_fetch_or(&pending, (uint32_t)(uintptr_t)arg);
    atomic_store(&limit, POKED);
    return NULL;
}

static void *take(void *unused) {
    (void)unused;
    atomic_store(&limit, STACK_LIMIT);
    taken = atomic_exchange(&pending, 0);
    return NULL;
}

int main(void) {
    pthread_t a, b, agent;
    pthread_create(&a, NULL, poke, (void *)(uintptr_t)TERMINATE);
    pthread_create(&b, NULL, poke, (void *)(uintptr_t)OTHER);
    pthread_create(&agent, NULL, take, NULL);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    pthread_join(agent, NULL);
    uint32_t left = atomic_load(&pending);
    assert((taken | left) == (TERMINATE | OTHER));
    assert((taken & left) == 0);
    assert(left == 0 || atomic_load(&limit) == POKED);
    return 0;
}
