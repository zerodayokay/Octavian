// regression: an embedder-sized cluster inbox bank keeps a pin table
// proportional to its inbox slots (a power of two, so PinPublicCell's probe mask
// stays valid), instead of the fixed InFlightPubCap every bank used to carry.
//
// [B-2]: a full pin table fails closed. A record whose public refs cannot all be
// pinned is rejected with only its own pins rolled back, so no in-flight
// `PublicRef` is ever queued unrooted for `PublicGC`.

import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import std.atomic

/// A small embedder bank, as Velox's per-app cluster asks for.
const Vx21SmallBankSlots: int = 32

/// Inbox slot counts swept for the power-of-two and floor/cap invariants.
const Vx21SweepSlots: int = 300

test "pin table scales with inbox slots as a power of two, capped at InFlightPubCap" (sys: &System) {
    Assert(PubPinCapFor(1) == MinPubPins)
    Assert(PubPinCapFor(Vx21SmallBankSlots) == Vx21SmallBankSlots * PubPinsPerInboxSlot)
    Assert(PubPinCapFor(DefaultClusterInboxSlots) == InFlightPubCap)
    Assert(PubPinCapFor(DefaultClusterInboxSlots * 2) == InFlightPubCap)
    for c in 1..Vx21SweepSlots {
        n := PubPinCapFor(c)
        Assert(n & (n - 1) == 0)
        Assert(n >= MinPubPins && n <= InFlightPubCap)
        Assert(n >= c * PubPinsPerInboxSlot)
    }

    var bank := try AgentInboxBank.New(sys.heap, Vx21SmallBankSlots)
    defer bank.Close()
    Assert(bank.pub_pins.Len() == PubPinCapFor(Vx21SmallBankSlots))

    var dflt := try AgentInboxBank.New(sys.heap, DefaultClusterInboxSlots)
    defer dflt.Close()
    Assert(dflt.pub_pins.Len() == InFlightPubCap)
}

/// The small bank's pin-table slots (`PubPinCapFor(Vx21SmallBankSlots)`).
const Vx21PinSlots: int = Vx21SmallBankSlots * PubPinsPerInboxSlot

/// Distinct cells a first, accepted record keeps in flight.
const Vx21HeldRefs: int = 200

/// Cells a second record shares with the first, and the fresh cells it adds past the table's free slots.
const Vx21SharedRefs: int = 50
const Vx21FreshRefs: int = 100

/// The receiver's `queueLimit`: far above every record here, so only the pin table can refuse.
const Vx21QueueLimit: u64 = 1_048_576

/// Cage registry id and slot capacity of the test cluster.
const Vx21ClusterId: u32 = 21
const Vx21RegistrySlots: int = 8

// The first cell index `PinPublicCell` roots: the cells below lie in the cage's null region.
Vx21FirstCell(): u32 {
    return Trunc[u32](cage.NullRegionSize >> 3)
}

// The pin count the table holds for cell `idx`, summed over every slot naming it.
Vx21PinsOf(bank: &AgentInboxBank, idx: u32): u64 {
    pins := bank.pub_pins.Items()
    var total: u64 = 0
    for i in 0..pins.Len() {
        // acquire; pairs with AcqRel CAS in PinPublicCell / UnpinPublicCell
        v := pins[i].Load(atomic.Acquire)
        if (v & 0xFFFF_FFFF) == u64(idx) {
            total += v >> 32
        }
    }
    return total
}

// The table slots holding any live pin.
Vx21LiveSlots(bank: &AgentInboxBank): int {
    pins := bank.pub_pins.Items()
    var live := 0
    for i in 0..pins.Len() {
        // acquire; pairs with AcqRel CAS in PinPublicCell / UnpinPublicCell
        if pins[i].Load(atomic.Acquire) != 0 {
            live += 1
        }
    }
    return live
}

// Fills `out` with synthetic public refs to cells `first + k` for `k` in `0..out.Len()`.
Vx21Refs(out: mut []PublicRef, first: u32) {
    for k in 0..out.Len() {
        out[k] = PublicRef(tag: word.TagObject, idx: first + Trunc[u32](k))
    }
}

// Pops the receiver's next record and unpins its refs, as a receiver consuming it does; true iff one was there.
Vx21Consume(bank: &AgentInboxBank, reg: &AgentRegistry, rid: AgentId, h: &Heap): bool {
    match bank.PopToReceiver(reg, rid) {
        .Item(env: env_pop) {
            InboxEnvelope(rec: got, loop_fn: _, loop_arg: _) := env_pop
            bank.UnpinRecordPublicRefs(&got)
            b_acc := got.accounted_bytes
            got.Release(h)
            bank.CompleteConsumed(rid.slot, b_acc)
            return true
        }
        _ {
            return false
        }
    }
}

test "[B-2]: a record overflowing the public pin table is rejected with only its own pins rolled back" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var reg := try AgentRegistry.New(&a, Vx21ClusterId, Vx21RegistrySlots)
    defer reg.Close()
    var bank := try AgentInboxBank.New(sys.heap, Vx21SmallBankSlots)
    defer bank.Close()
    Assert(bank.pub_pins.Len() == Vx21PinSlots)

    c_recv := reg.SpawnSlot(true, false).Must()
    rid := reg.IdOf(&c_recv)
    var b_recv := trusted.AgentBlock.New(c_recv)
    defer {
        _ = b_recv.Free()
    }
    bank.PrepareOccupant(rid.slot, rid.signifier, Vx21QueueLimit, 0)
    Assert(reg.LookupLive(rid).Must().SetStartingToIdle())
    c_send := reg.SpawnSlot(true, false).Must()
    sid := reg.IdOf(&c_send)
    var b_send := trusted.AgentBlock.New(c_send)
    defer {
        _ = b_send.Free()
    }
    bank.PrepareOccupant(sid.slot, sid.signifier, Vx21QueueLimit, 0)
    Assert(reg.LookupLive(sid).Must().SetStartingToIdle())
    first := Vx21FirstCell()
    no_bytes: [0]u8 = []
    no_blocks: [0]TransferredBlock = []

    // 1. A record holding exactly the table's worth of distinct cells is accepted with every cell rooted once.
    var full: [Vx21PinSlots]PublicRef = [PublicRef(tag: word.TagObject, idx: 0); Vx21PinSlots]
    Vx21Refs(mut full[..], first)
    r_full := try InboxRecord.WithParts(sys.heap, InboxRecordKind.Data, sid, &no_bytes, &full, &no_blocks, 0)
    Assert(bank.PushRecord(&reg, rid, r_full, false) == InboxPushStatus.Ok)
    for k in 0..Vx21PinSlots {
        Assert(Vx21PinsOf(&bank, first + Trunc[u32](k)) == 1)
    }
    Assert(Vx21Consume(&bank, &reg, rid, sys.heap))
    Assert(Vx21LiveSlots(&bank) == 0)

    // 2. One cell past the table: rejected, and nothing it pinned before the table filled stays pinned.
    var over: [Vx21PinSlots + 1]PublicRef = [PublicRef(tag: word.TagObject, idx: 0); Vx21PinSlots + 1]
    Vx21Refs(mut over[..], first)
    r_over := try InboxRecord.WithParts(sys.heap, InboxRecordKind.Data, sid, &no_bytes, &over, &no_blocks, 0)
    Assert(bank.PushRecord(&reg, rid, r_over, false) == InboxPushStatus.OutOfMemory)
    Assert(Vx21LiveSlots(&bank) == 0)
    Assert(!Vx21Consume(&bank, &reg, rid, sys.heap))

    // 3. A second record sharing cells with an in-flight first one overflows: the first record's pins stay exact.
    var held: [Vx21HeldRefs]PublicRef = [PublicRef(tag: word.TagObject, idx: 0); Vx21HeldRefs]
    Vx21Refs(mut held[..], first)
    r_held := try InboxRecord.WithParts(sys.heap, InboxRecordKind.Data, sid, &no_bytes, &held, &no_blocks, 0)
    Assert(bank.PushRecord(&reg, rid, r_held, false) == InboxPushStatus.Ok)
    var mixed: [Vx21SharedRefs + Vx21FreshRefs]PublicRef = [PublicRef(tag: word.TagObject, idx: 0); Vx21SharedRefs + Vx21FreshRefs]
    Vx21Refs(mut mixed[..Vx21SharedRefs], first)
    Vx21Refs(mut mixed[Vx21SharedRefs..], first + Trunc[u32](Vx21HeldRefs))
    r_mixed := try InboxRecord.WithParts(sys.heap, InboxRecordKind.Data, sid, &no_bytes, &mixed, &no_blocks, 0)
    Assert(bank.PushRecord(&reg, rid, r_mixed, false) == InboxPushStatus.OutOfMemory)
    for k in 0..Vx21HeldRefs {
        Assert(Vx21PinsOf(&bank, first + Trunc[u32](k)) == 1)
    }
    for k in 0..Vx21FreshRefs {
        Assert(Vx21PinsOf(&bank, first + Trunc[u32](Vx21HeldRefs + k)) == 0)
    }
    Assert(Vx21LiveSlots(&bank) == Vx21HeldRefs)

    // 4. Only the accepted record was queued; consuming it empties the table.
    Assert(Vx21Consume(&bank, &reg, rid, sys.heap))
    Assert(!Vx21Consume(&bank, &reg, rid, sys.heap))
    Assert(Vx21LiveSlots(&bank) == 0)
}
