// A nursery bump cannot collect or call user code. Without room in the
// already-open block the caller uses its regular rooted allocator. The
// body starts with word 1, and all reference fields of these fresh
// nursery cells are initialized before any pointer to them is published.

import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_object.elements

FreshBlock(c: &cage.Cage, nursery: &halo.Nursery, agent: &cx.Cx, sid: u32): bool {
    return !(sid == 0 || agent.stress != 0 || agent.collect_due != 0 || halo.Flagged(agent) ||
        !nursery.Attached() || nursery.SamplingEnabled() || nursery.OpenBlock() == 0 ||
        agent.cage_base != c.ObjBase())
}

/// The body must cover every slot after the header in the ordinary shape.
export TryFreshObject(
    c: &cage.Cage, bt: &trusted.BlockTable, nursery: mut halo.Nursery,
    agent: mut cx.Cx, sid: u32, body: []u64,
): ?word.Value {
    if !FreshBlock(c, &*nursery, &*agent, sid) {
        return none
    }
    bytes := cage.CellHeaderBytes +% Cast[u64](body.Len()) *% Cast[u64](SizeOf[u64]())
    idx := halo.BumpAlloc(agent, bytes) else { return none }
    if !nursery.InitPlacementOpen(c, &*agent, idx, bytes, sid, elements.KindPackedInt32, 0, 0) ||
        !bt.CellInitWords(c, idx, bytes, cage.CellHeaderBytes, body) {
        agent.flags = agent.flags | cx.FlagIntegrity
        return some(word.Term)
    }
    return some(word.EncodeObjectUnchecked(idx))
}

/// Maximum number of staged values in a single nursery array allocation.
export const SmallArraySlots: int = 8
const StorePrefixWords: int = 2
const SmallStoreWords: int = StorePrefixWords + SmallArraySlots
const ArrayBytes: u64 = elements.OffArrayLength + cage.GranuleBytes
const PairShift: u32 = 32

// A packed store holds two 32-bit slots or one 64-bit slot per word.
// Write the exact-capacity store before publishing its owning array.
PackFreshStore(body: mut []u64, values: []word.Value, kind: u8) {
    n := Cast[u64](values.Len())
    body[0] = n | (n << PairShift)
    body[1] = 0
    if kind == elements.KindPackedRef32 || kind == elements.KindPackedInt32 {
        for i in 0..values.Len() {
            at := StorePrefixWords + i / 2
            bits := u64(Trunc[u32](values[i]))
            if i % 2 == 0 {
                body[at] = bits
            } else {
                body[at] = body[at] | (bits << PairShift)
            }
        }
        return
    }
    for i in 0..values.Len() {
        v := values[i]
        body[StorePrefixWords + i] = if kind == elements.KindPackedDouble && word.IsInt32(v) {
            f64(word.UnboxInt32(v)).Bits()
        } else {
            v
        }
    }
}

/// For the intrinsic array root (one length word, no inline properties).
/// Reserve both cells at once, so failure to bump leaves no partial array
/// and a successful placement cannot move the values on the caller's stack.
export TryFreshPackedArray(
    c: &cage.Cage, bt: &trusted.BlockTable, nursery: mut halo.Nursery,
    agent: mut cx.Cx, sid: u32, values: []word.Value,
): ?word.Value {
    if values.Len() == 0 || values.Len() > SmallArraySlots || !FreshBlock(c, &*nursery, &*agent, sid) {
        return none
    }
    var ct := elements.CellFor(values[0])
    for i in 1..values.Len() {
        ct = elements.JoinCell(ct, elements.CellFor(values[i]))
    }
    kind := elements.KindOf(ct, false)
    len := Cast[u32](values.Len())
    size := elements.LatticeStoreBytes(kind, len)
    arr := halo.BumpAlloc(agent, ArrayBytes +% size) else { return none }
    store := arr +% Trunc[u32](ArrayBytes / cage.GranuleBytes)
    var body: [SmallStoreWords]u64 = [0; SmallStoreWords]
    PackFreshStore(mut body, values, kind)
    words := Cast[int]((size -% cage.CellHeaderBytes) / cage.GranuleBytes)
    bounds := nursery.OpenBounds(&*agent)
    if !nursery.InitPlacementOpen(c, &*agent, store, size, elements.LayoutOfKind(kind), 0, 0, 0) ||
        !bt.CellInitWords(c, store, size, cage.CellHeaderBytes, body[..words]) ||
        !nursery.InitPlacementOpen(c, &*agent, arr, ArrayBytes, sid, kind, 0, 0) ||
        !c.InitWord1(bounds, arr, ArrayBytes, store, 0) ||
        !c.InitValueSlot(bounds, arr, ArrayBytes, elements.OffArrayLength, word.BoxInt32(Cast[i32](len))) {
        agent.flags = agent.flags | cx.FlagIntegrity
        return some(word.Term)
    }
    return some(word.EncodeObjectUnchecked(arr))
}

/// Load small argument lists from their up-to-date roots after trap lookup.
export TryPackedListIn(env: mut Env, t: &Temps, first: u64, n: int): ?word.Value {
    if n <= 0 || n > SmallArraySlots { return none }
    sid := EmptyArrayShape(env) else { return none }
    var args: [SmallArraySlots]word.Value = [word.Undefined; SmallArraySlots]
    for i in 0..n {
        args[i] = t.Load(&*env.vs, first +% Cast[u64](i))
    }
    return TryFreshPackedArray(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx, sid, args[..n])
}
