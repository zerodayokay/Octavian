import oct_exec.agents
import oct_heap.cage
import oct_heap.halo
import oct_heap.roots
import oct_heap.trusted

/// `04-agents.md` A6: `SharePass2` takes `&roots.Heap` only, so an attempt inside Pass 2 (or any helper with its
/// signature) to obtain mutable allocating heap capability (`hp.CxMut()`) is rejected at compile time.
export AttemptAllocInPass2(
    hp: &roots.Heap,
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    pub_starts: mut halo.PublicStarts,
    freeze_plans: []agents.FreezePlan,
    entries: []halo.PublishEntry,
): u32 {
    _ = hp.CxMut()
    return agents.SharePass2(hp, c, mut *bt, mut *pub_starts, freeze_plans, entries)
}
