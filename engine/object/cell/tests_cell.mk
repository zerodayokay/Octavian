import oct_base.hash
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.walk
import oct_heap.word
import oct_platform.vm
import std.atomic
import std.runtime

test "object cell word 0 field widths, O3 gc bits, word 1 ref32, and V5 inline value slots" (sys: &System) {
    Assert(Layer() >= 6)
    Assert(ObjectCellSize(0, 0) == 16)
    Assert(ObjectCellSize(0, 2) == 32)
    Assert(ObjectCellSize(1, 3) == 48)
    Assert(InlineSlotOffset(0, 0) == 16)
    Assert(InlineSlotOffset(0, 1) == 24)
    Assert(InlineSlotOffset(2, 1) == 40)

    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut tbl)

    block_off := cage.NullRegionSize
    c.CommitObjectRange(&tbl, block_off, cage.BlockSize) else {
        Assert(false)
        return
    }
    defer {
        c.DecommitObjectRange(&tbl, block_off, cage.BlockSize) else {}
    }

    start_idx := Trunc[u32](block_off >> 3)
    cell_size := ObjectCellSize(0, 2) // 32 bytes = 4 granules
    bounds := cage.NurseryBounds(
        start_index: start_idx,
        top_index: start_idx +% 4,
        limit_index: start_idx +% 4096,
    )

    // Initialize word 0 and word 1 at exact field widths (no 8-byte access to word 0 or word 1).
    Assert(InitObjectHeader(&c, bounds, start_idx, cell_size, 0x0000_0105, 0xFF, cage.GcBarrier, 0x0011_2233, 0x0044_5566))
    Assert(ShapeId(&c, bounds, start_idx, cell_size) == 0x0000_0105)
    // Kind byte masks bits 5..7 to zero.
    Assert(ElementsKind(&c, bounds, start_idx, cell_size) == cage.KindMask)
    Assert(GcFlags(&c, bounds, start_idx, cell_size) == cage.GcBarrier)
    Assert(Hash16(&c, bounds, start_idx, cell_size) == 0)
    Assert(ElementsRef(&c, bounds, start_idx, cell_size) == 0x0011_2233)
    Assert(OverflowRef(&c, bounds, start_idx, cell_size) == 0x0044_5566)

    // Mutate each word 0 field independently and confirm adjacent fields never clobber.
    Assert(SetShapeId(&c, bounds, start_idx, cell_size, 0x0000_0299))
    Assert(SetElementsKind(&c, bounds, start_idx, cell_size, 0x07))
    old_gc := SetGcFlags(&c, bounds, start_idx, cell_size, cage.GcPublic | cage.GcPinned | cage.GcAged)
    Assert(old_gc == cage.GcBarrier)
    old_gc2 := ClearGcFlags(&c, bounds, start_idx, cell_size, cage.GcBarrier)
    Assert(old_gc2 == (cage.GcBarrier | cage.GcPublic | cage.GcPinned | cage.GcAged))

    // O5: hash16 == 0 is the "no hash yet" sentinel and must be rejected.
    cas0 := AssignHash16(&c, bounds, start_idx, cell_size, 0)
    Assert(!cas0.ok && cas0.value == 0)
    Assert(Hash16(&c, bounds, start_idx, cell_size) == 0)

    cas1 := AssignHash16(&c, bounds, start_idx, cell_size, 0xCAFE)
    Assert(cas1.ok && cas1.value == 0)
    cas2 := AssignHash16(&c, bounds, start_idx, cell_size, 0x1234)
    Assert(!cas2.ok && cas2.value == 0xCAFE)

    // Verify all four word 0 fields stay intact.
    Assert(ShapeId(&c, bounds, start_idx, cell_size) == 0x0000_0299)
    Assert(ElementsKind(&c, bounds, start_idx, cell_size) == 0x07)
    Assert(GcFlags(&c, bounds, start_idx, cell_size) == (cage.GcPublic | cage.GcPinned | cage.GcAged))
    Assert(Hash16(&c, bounds, start_idx, cell_size) == 0xCAFE)

    // Word 1 independent ref32 updates (O11).
    Assert(SetElementsRef(&c, bounds, start_idx, cell_size, 0x00AA_BBCC))
    Assert(ElementsRef(&c, bounds, start_idx, cell_size) == 0x00AA_BBCC)
    Assert(OverflowRef(&c, bounds, start_idx, cell_size) == 0x0044_5566)
    Assert(SetOverflowRef(&c, bounds, start_idx, cell_size, 0x00DD_EEFF))
    Assert(ElementsRef(&c, bounds, start_idx, cell_size) == 0x00AA_BBCC)
    Assert(OverflowRef(&c, bounds, start_idx, cell_size) == 0x00DD_EEFF)

    // Inline Value slots (O7, V5).
    v0 := word.Box(1.5)
    v1 := word.BoxInt32(-42)
    Assert(InitInlineSlot(&c, bounds, start_idx, cell_size, 0, 0, v0))
    Assert(InitInlineSlot(&c, bounds, start_idx, cell_size, 0, 1, v1))
    Assert(LoadInlineSlot(&c, bounds, start_idx, cell_size, 0, 0) == v0)
    Assert(LoadInlineSlot(&c, bounds, start_idx, cell_size, 0, 1) == v1)

    v1_next := word.EncodeObjectUnchecked(start_idx)
    Assert(StoreInlineSlot(&c, bounds, start_idx, cell_size, 0, 1, v1_next))
    Assert(LoadInlineSlot(&c, bounds, start_idx, cell_size, 0, 0) == v0)
    Assert(LoadInlineSlot(&c, bounds, start_idx, cell_size, 0, 1) == v1_next)

    // O6 forwarding sequence writes new_index to shape_id and sets GcForwarded without clobbering kind/hash16.
    pre_fwd := ForwardTo(&c, bounds, start_idx, cell_size, start_idx +% 16)
    Assert((pre_fwd & cage.GcForwarded) == 0)
    Assert((GcFlags(&c, bounds, start_idx, cell_size) & cage.GcForwarded) != 0)
    Assert(ShapeId(&c, bounds, start_idx, cell_size) == start_idx +% 16)
    Assert(ElementsKind(&c, bounds, start_idx, cell_size) == 0x07)
    Assert(Hash16(&c, bounds, start_idx, cell_size) == 0xCAFE)
}

test "L1-17 O9 O10 O11 instance-type table populated from oct_object.cell in trusted space" {
    var tbl := trusted.InstanceTypeTable.NewDefault() else {
        Assert(false)
        return
    }
    defer tbl.Release()
    PopulateInstanceTypeTable(mut tbl) else {
        Assert(false)
        return
    }

    // Every O10 type (1..49, 53..60) and engine-internal layout (128..137) is registered except the flat and thin
    // strings, whose rows `oct_object.string` registers with their sizing rules (heap-access ruling), and the BigInt
    // cell, whose row `oct_object.bigint` registers with its limb count (BG1, L-409); 50..52 are owned by
    // `oct_object.exotic` (SharedArray, Mutex, Condition). And the exotic-get flag is set exactly for PR4's types.
    var t: u16 = 1
    for t <= 137 {
        if t <= 49 || (t >= InstanceWasmModule && t <= InstanceSuspension) || t >= 128 {
            d := tbl.Get(t)
            owned_elsewhere := t == InstanceInternalStringFlat || t == InstanceInternalStringThin || t == InstanceInternalBigInt
            Assert(d.IsValid() == !owned_elsewhere)
            Assert(owned_elsewhere || (d.instance_type == t && ((d.flags & trusted.InstFlagExoticGet) != 0) == IsExoticGetType(t)))
        }
        t = t +% 1
    }
    Assert(!tbl.Get(138).IsValid())
    Assert(IsExoticGetType(InstanceGlobalObject) && IsExoticGetType(InstanceFloat64Array))
    Assert(!IsExoticGetType(InstanceBoundFunction) && !IsExoticGetType(InstanceUnmappedArguments))

    for col in [InstanceMap, InstanceSet] {
        d := tbl.Get(col)
        Assert(d.CellSize(0) == 24 && d.FieldKindAt(0) == trusted.FieldKindRef32Lo)
    }
    for cursor in [InstanceMapIterator, InstanceSetIterator] {
        d := tbl.Get(cursor)
        Assert(d.CellSize(0) == 48 && d.FieldKindAt(0) == trusted.FieldKindValue)
        Assert(d.FieldKindAt(1) == trusted.FieldKindRaw && d.FieldKindAt(2) == trusted.FieldKindRaw && d.FieldKindAt(3) == trusted.FieldKindRaw)
    }

    suspension := tbl.Get(InstanceSuspension)
    Assert(suspension.CellSize(0) == 32 && suspension.FieldKindAt(0) == trusted.FieldKindRaw)
    Assert(suspension.FieldKindAt(1) == trusted.FieldKindRef32Pair)

    // ArrayBuffer carries 2 raw internal words (+16 meta, +24 ext); SharedArrayBuffer stays at 1 raw word.
    d_ab := tbl.Get(InstanceArrayBuffer)
    Assert(d_ab.fixed_internal_words == 2 && d_ab.FieldKindAt(0) == trusted.FieldKindRaw && d_ab.FieldKindAt(1) == trusted.FieldKindRaw && d_ab.CellSize(0) == 32)
    d_sab := tbl.Get(InstanceSharedArrayBuffer)
    Assert(d_sab.fixed_internal_words == 1 && d_sab.FieldKindAt(0) == trusted.FieldKindRaw && d_sab.CellSize(0) == 24)

    // WebAssembly host cell layouts: Module/Table/Global have 1 raw word (24B); Instance/Memory add 1 traced value slot (32B).
    for wt in [InstanceWasmModule, InstanceWasmTable, InstanceWasmGlobal] {
        dw := tbl.Get(wt)
        Assert(dw.fixed_internal_words == 1 && dw.has_word1_refs == 1 && dw.FieldKindAt(0) == trusted.FieldKindRaw && dw.CellSize(0) == 24)
    }
    for wt in [InstanceWasmInstance, InstanceWasmMemory] {
        dw := tbl.Get(wt)
        Assert(dw.fixed_internal_words == 2 && dw.has_word1_refs == 1 && dw.FieldKindAt(0) == trusted.FieldKindRaw && dw.FieldKindAt(1) == trusted.FieldKindValue && dw.CellSize(0) == 32)
    }

    d_ord := tbl.Get(InstanceOrdinary)
    Assert(d_ord.fixed_internal_words == 0 && d_ord.CellSize(2) == 32)
    d_arr := tbl.Get(InstanceArray)
    Assert(d_arr.fixed_internal_words == 1 && d_arr.FieldKindAt(0) == trusted.FieldKindValue && d_arr.CellSize(0) == 24)
    d_fn := tbl.Get(InstanceFunction)
    Assert(d_fn.var_kind == trusted.VarCaptures && d_fn.var_count_offset == 24 && d_fn.var_unit == 8)
    // The overflow store's slots are property slots, counted at byte 12 (O7; review QR1, QR6).
    d_ov := tbl.Get(InstanceInternalOverflow)
    Assert(d_ov.var_kind == trusted.VarSlots && u64(d_ov.var_count_offset) == OffOverflowCap && d_ov.var_unit == 8)
    Assert(d_fn.FieldKindAt(0) == trusted.FieldKindRaw && d_fn.FieldKindAt(2) == trusted.FieldKindValue)
    Assert(d_fn.CellSize(4) == 72)
    d_dyn := tbl.Get(InstanceInternalDynEnv)
    Assert((d_dyn.flags & trusted.InstFlagNoWord1) != 0 && d_dyn.CellSize(0) == 32)
    d_cell := tbl.Get(InstanceInternalCell)
    Assert(d_cell.CellSize(0) == 16 && d_cell.FieldKindAt(0) == trusted.FieldKindValue)

    // SX8: a corrupted instance type masks into the committed table.
    Assert(!tbl.Get(0).IsValid())
    Assert(tbl.Get(256 +% InstanceOrdinary).instance_type == InstanceOrdinary)
}

test "L1-17 O7 overflow stores grow by doubling, keep slots and hash, and fill the tail with undefined" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut tbl)
    block_off := cage.NullRegionSize
    c.CommitObjectRange(&tbl, block_off, cage.BlockSize) else {
        Assert(false)
        return
    }
    defer {
        c.DecommitObjectRange(&tbl, block_off, cage.BlockSize) else {}
    }

    start_idx := Trunc[u32](block_off >> 3)
    obj_idx := start_idx
    obj_size := ObjectCellSize(0, 2)
    ov1_idx := obj_idx +% 4
    ov1_cap := NextOverflowCapacity(0, 1)
    ov1_size := OverflowCellSize(ov1_cap)
    ov2_idx := ov1_idx +% 6
    ov2_cap := NextOverflowCapacity(ov1_cap, 5)
    ov2_size := OverflowCellSize(ov2_cap)
    Assert(ov1_cap == 4 && ov2_cap == 8 && NextOverflowCapacity(8, 40) == 40 && NextOverflowCapacity(8, 1) == 16)
    bounds := cage.NurseryBounds(start_index: start_idx, top_index: ov2_idx +% 10, limit_index: start_idx +% 4096)

    Assert(InitObjectHeader(&c, bounds, obj_idx, obj_size, 300, 0, 0, 0, 0))
    Assert(GrowOverflowStore(&c, bounds, obj_idx, obj_size, 0, ov1_idx, ov1_cap, 0))
    Assert(OverflowRef(&c, bounds, obj_idx, obj_size) == ov1_idx)
    Assert(OverflowCapacity(&c, bounds, ov1_idx, ov1_size) == 4 && OverflowHash(&c, bounds, ov1_idx, ov1_size) == 0)
    for s in 0..4 {
        Assert(LoadOverflowSlot(&c, bounds, ov1_idx, ov1_size, Cast[u32](s)) == word.Undefined)
    }
    Assert(StoreOverflowSlot(&c, bounds, ov1_idx, ov1_size, 0, word.BoxInt32(11)))
    Assert(StoreOverflowSlot(&c, bounds, ov1_idx, ov1_size, 3, word.Box(3.5)))
    Assert(c.StoreRef32(bounds, ov1_idx, ov1_size, OffOverflowHash, 0xABCD_1234))

    // Growing never shrinks and keeps the hash and every slot (O7, OS6).
    Assert(!GrowOverflowStore(&c, bounds, obj_idx, obj_size, ov1_idx, ov2_idx, 2, 0))
    Assert(GrowOverflowStore(&c, bounds, obj_idx, obj_size, ov1_idx, ov2_idx, ov2_cap, 0))
    Assert(OverflowRef(&c, bounds, obj_idx, obj_size) == ov2_idx)
    Assert(OverflowCapacity(&c, bounds, ov2_idx, ov2_size) == 8)
    Assert(OverflowHash(&c, bounds, ov2_idx, ov2_size) == 0xABCD_1234)
    Assert(LoadOverflowSlot(&c, bounds, ov2_idx, ov2_size, 0) == word.BoxInt32(11))
    Assert(LoadOverflowSlot(&c, bounds, ov2_idx, ov2_size, 1) == word.Undefined)
    Assert(LoadOverflowSlot(&c, bounds, ov2_idx, ov2_size, 3) == word.Box(3.5))
    Assert(LoadOverflowSlot(&c, bounds, ov2_idx, ov2_size, 7) == word.Undefined)
}

/// One agent's object-state record over `alloc`, for the hash tests.
TestHashAgent(alloc: &trusted.AgentTrustedAlloc, ts_base: u64, agent_cx: mut cx.Cx, agent_id: u32): OutOfMemory!halo.AgentObjectState from alloc {
    agent_cx.agent_id = agent_id
    return try halo.AgentObjectState.New(alloc, ts_base, 1, 2, agent_cx)
}

test "L1-18 O5 HS3: an agent's hashes come from its record's generator and stay with the object as it moves" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var alloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer {
        _ = alloc.Release()
    }
    var agent_cx := cx.NewCx()
    var state := try TestHashAgent(&alloc, ts_base, mut agent_cx, 3)
    defer state.Release(mut agent_cx)
    secret1 := hash.Secret.New(0x1122_3344_5566_7788, 0x99AA_BBCC_DDEE_FF00)
    secret2 := hash.Secret.New(0x0102_0304_0506_0708, 0x090A_0B0C_0D0E_0F10)
    hasher := AgentHashGen.New(&state, 3, secret1)

    // The generator is HS3's: seeded from the agent id and the secret, a counter through the keyed mix, and its state
    // is in the record's HS3 words (read here through the allocator, the record's own address), so a second handle
    // over the same record continues the same sequence.
    var expect := hash.IdentityHashState.New(3, secret1)
    Assert(alloc.ReadU64(state.Addr(), halo.OffStatePrngS0) == expect.seed)
    Assert(hasher.Next() == hash.NextIdentityHash(mut expect, secret1))
    Assert(alloc.ReadU64(state.Addr(), halo.OffStatePrngS1) == expect.counter)
    again := AgentHashGen(state: &state, secret: secret1, seed: state.HashSeed())
    Assert(again.Next() == hash.NextIdentityHash(mut expect, secret1))
    var other := hash.IdentityHashState.New(3, secret2)
    var mine := hash.IdentityHashState.New(3, secret1)
    Assert(hash.NextIdentityHash(mut other, secret2) != hash.NextIdentityHash(mut mine, secret1))

    block_off := cage.NullRegionSize
    try c.CommitObjectRange(&tbl, block_off, cage.BlockSize)
    defer {
        c.DecommitObjectRange(&tbl, block_off, cage.BlockSize) else {}
    }
    start_idx := Trunc[u32](block_off >> 3)
    obj := start_idx
    empty_ov := start_idx +% 4
    big_ov := start_idx +% 6
    moved := start_idx +% 12
    obj_size := ObjectCellSize(0, 2)
    bounds := cage.NurseryBounds(start_index: start_idx, top_index: start_idx +% 32, limit_index: start_idx +% 4096)

    // First hash of an object with no overflow store: an empty 16-byte store holds the full hash, hash16 its low half.
    Assert(InitObjectHeader(&c, bounds, obj, obj_size, 301, 0, 0, 0, 0))
    Assert(PrivateObjectIdentityHash(&c, bounds, obj, obj_size, 0, &hasher).IsNone())
    h1 := PrivateObjectIdentityHash(&c, bounds, obj, obj_size, empty_ov, &hasher).Must()
    Assert((h1 & 0xFFFF) != 0 && Hash16(&c, bounds, obj, obj_size) == Trunc[u16](h1))
    Assert(OverflowRef(&c, bounds, obj, obj_size) == empty_ov && OverflowCapacity(&c, bounds, empty_ov, 16) == 0)
    Assert(PrivateObjectIdentityHash(&c, bounds, obj, obj_size, 0, &hasher).Must() == h1)

    // The hash is not derived from the address: it survives the store's growth and the object's move.
    Assert(GrowOverflowStore(&c, bounds, obj, obj_size, empty_ov, big_ov, 4, 0))
    Assert(InitObjectHeader(&c, bounds, moved, obj_size, 301, 0, cage.GcAged, 0, big_ov))
    _ = AssignHash16(&c, bounds, moved, obj_size, Hash16(&c, bounds, obj, obj_size))
    Assert(PrivateObjectIdentityHash(&c, bounds, moved, obj_size, 0, &hasher).Must() == h1)

    // An object with an overflow store and no hash yet gets its hash in that store's word 1.
    obj2 := start_idx +% 16
    ov2 := start_idx +% 20
    Assert(InitObjectHeader(&c, bounds, obj2, obj_size, 301, 0, 0, 0, 0))
    Assert(GrowOverflowStore(&c, bounds, obj2, obj_size, 0, ov2, 4, 0))
    h2 := PrivateObjectIdentityHash(&c, bounds, obj2, obj_size, 0, &hasher).Must()
    Assert(h2 != h1 && OverflowHash(&c, bounds, ov2, OverflowCellSize(4)) == h2)
}

/// The one-value race's secret; each agent's generator is seeded from it and the agent id, so agents draw differently.
const PinSecret: hash.Secret = hash.Secret(k0: 0xDEAD_BEEF_CAFE_BABE, k1: 0x1234_5678_9ABC_DEF0)

/// Rounds of the race: each round's cells are fresh, so every round is a first hash (O5).
const PinRounds: u32 = 32

/// Granules one round's cells take: a pinned cell (4), a cell with an overflow store (4), and that store (6).
const PinRoundGranules: u32 = 16

/// What the one-value race's agents share: the heap they hash in, where the rounds' cells start, the barrier, and
/// each agent's digest of the values it got.
view struct PinRace {
    c: &cage.Cage
    bt: &trusted.BlockTable
    pool: &trusted.TrustedPool
    pinned: &trusted.ConcurrentTable[u32, u32]
    ts_base: u64
    base: u32
    ready: atomic.Atomic[u32]
    digests: [8]atomic.Atomic[u64]
    errors: atomic.Atomic[u32]
}

/// Lays out one round's public cells at `cell` (O5's two public paths): a pinned cell with no overflow store, and at
/// `cell + 4` a cell whose 4-slot overflow store, at `cell + 8`, holds no hash yet.
InitPinRound(c: &cage.Cage, bt: &trusted.BlockTable, cell: u32, obj_size: u64): bool {
    ov_size := OverflowCellSize(4)
    if !bt.SetStartBit(cell) || !bt.SetStartBit(cell +% 4) || !bt.SetStartBit(cell +% 8) {
        return false
    }
    if !bt.CellInitWord0(c, cell, obj_size, 300, 0, cage.GcPublic | cage.GcPinned, 0) || !bt.CellInitWord1(c, cell, obj_size, 0, 0) {
        return false
    }
    if !bt.CellInitWord0(c, cell +% 4, obj_size, 300, 0, cage.GcPublic, 0) || !bt.CellInitWord1(c, cell +% 4, obj_size, 0, cell +% 8) {
        return false
    }
    return bt.CellInitWord0(c, cell +% 8, ov_size, InternalShapeOverflowStore, 0, cage.GcPublic, 0) && bt.CellInitWord1(c, cell +% 8, ov_size, 0, 4)
}

/// Agent `agent_id`, with its own allocator, object-state record and generator, waits until 8 agents are set up, then
/// hashes the first `rounds` rounds' two cells in order; returns a digest of every value it got.
PinRaceAgent(race: &PinRace, agent_id: u32, rounds: u32): vm.Error!u64 {
    var alloc := trusted.AgentTrustedAlloc.New(race.pool, 65_536)
    defer {
        _ = alloc.Release()
    }
    var agent_cx := cx.NewCx()
    var state := try TestHashAgent(&alloc, race.ts_base, mut agent_cx, agent_id)
    defer state.Release(mut agent_cx)
    hasher := AgentHashGen.New(&state, agent_id, PinSecret)
    // acq_rel; pairs with the other agents' acquire loads below
    _ = race.ready.FetchAdd(1, atomic.AcqRel)
    // acquire; no agent hashes before all 8 can, so they meet on the same cells
    for race.ready.Load(atomic.Acquire) < 8 {}
    obj_size := ObjectCellSize(0, 2)
    var digest: u64 = 0
    for r in 0..rounds {
        cell := race.base +% (r *% PinRoundGranules)
        hp := try PinnedObjectIdentityHash(race.c, race.bt, race.pool, race.pinned, cell, obj_size, &hasher)
        ho := try PinnedObjectIdentityHash(race.c, race.bt, race.pool, race.pinned, cell +% 4, obj_size, &hasher)
        digest = trusted.Mix64(digest ^ ((u64(hp) << 32) | u64(ho)))
    }
    return digest
}

PinRaceTask(race: &PinRace, agent_id: u32) {
    d := PinRaceAgent(race, agent_id, PinRounds) else {
        // acq_rel; an agent that failed before the barrier still counts, so the others never wait for it
        _ = race.ready.FetchAdd(1, atomic.AcqRel)
        // acq_rel; pairs with the acquire load after the scope joins
        _ = race.errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    // release; pairs with the acquire loads after the scope joins
    race.digests[Cast[int](agent_id -% 1)].Store(d, atomic.Release)
}

PinRaceCarrier(d_io: Io, race: &PinRace, agent_id: u32) {
    scope s := d_io.Scope() {
        s.go PinRaceTask(race, agent_id)
    }
}

test "L1-18 O5 one value from 8 agents at once, over 32 rounds: through the pinned-hash table and a public overflow store" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 4, 4_194_304)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var pinned_hashes := try trusted.ConcurrentTable[u32, u32].New(&pool, 16, HashCageIndex, EqCageIndex)
    defer pinned_hashes.Release(&pool)
    try c.CommitChunk(&tbl, 1)
    defer {
        c.DecommitChunk(&tbl, 1) else {}
    }
    try bt.EnsureChunkMeta(&pool, 1)
    blk_idx: u32 = 128
    Assert(bt.TryTransitionState(blk_idx, trusted.BlockStatePublic, 0, 0))
    obj_size := ObjectCellSize(0, 2)
    base := blk_idx *% 4096
    for r in 0..PinRounds {
        Assert(InitPinRound(&c, &bt, base +% (r *% PinRoundGranules), obj_size))
    }

    // 8 agents, each with its own generator, hash every round's two cells, starting together.
    var race := PinRace(
        c: &c,
        bt: &bt,
        pool: &pool,
        pinned: &pinned_hashes,
        ts_base: ts_base,
        base: base,
        ready: atomic.Atomic[u32].New(0),
        digests: [
            atomic.Atomic[u64].New(0),
            atomic.Atomic[u64].New(0),
            atomic.Atomic[u64].New(0),
            atomic.Atomic[u64].New(0),
            atomic.Atomic[u64].New(0),
            atomic.Atomic[u64].New(0),
            atomic.Atomic[u64].New(0),
            atomic.Atomic[u64].New(0),
        ],
        errors: atomic.Atomic[u32].New(0),
    )
    scope sh := sys.io.Scope() {
        for t in 1..9 {
            sh.go PinRaceCarrier(runtime.Dedicated(sys.io), &race, Trunc[u32](t))
        }
    }
    // acquire; pairs with the AcqRel FetchAdd in the tasks
    Assert(race.errors.Load(atomic.Acquire) == 0)
    // Every agent got the same value for every cell (O5).
    // acquire; pairs with the release stores in the tasks
    d := race.digests[0].Load(atomic.Acquire)
    for i in 1..8 {
        // acquire; as above
        Assert(race.digests[i].Load(atomic.Acquire) == d)
    }

    // A pinned cell's hash is in the pinned-hash table, the other cell's in its store's word 1, and each header's hash16
    // holds its hash's low half.
    Assert(pinned_hashes.Len() == PinRounds)
    for r in 0..PinRounds {
        cell := base +% (r *% PinRoundGranules)
        hp := pinned_hashes.Get(cell).Must()
        ho := bt.CellLoadRef32(&c, cell +% 8, OverflowHeaderBytes, OffOverflowHash)
        Assert(ho != 0 && pinned_hashes.Get(cell +% 4).IsNone())
        Assert(bt.CellCasAux16(&c, cell, obj_size, 0, 1).value == Trunc[u16](hp))
        Assert(bt.CellCasAux16(&c, cell +% 4, obj_size, 0, 1).value == Trunc[u16](ho))
    }

    // Once set, hash16 is only read: with the block read-only, as an image cell's page is (02 IMG3), a ninth agent
    // hashing round 0's cells writes nothing and gets the same values.
    h0 := pinned_hashes.Get(base).Must()
    h0_ov := bt.CellLoadRef32(&c, base +% 8, OverflowHeaderBytes, OffOverflowHash)
    blk_off := u64(base) << 3
    try c.ProtectObjectRange(&tbl, blk_off, cage.BlockSize, vm.Prot.Read)
    defer {
        c.ProtectObjectRange(&tbl, blk_off, cage.BlockSize, vm.Prot.ReadWrite) else {}
    }
    Assert(try PinRaceAgent(&race, 9, 1) == trusted.Mix64((u64(h0) << 32) | u64(h0_ov)))
}

test "Q-C: HV1-lite sizes a real overflow store through the populated instance-type table by its shape id 130" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 4, 4_194_304)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try PopulateInstanceTypeTable(mut types)
    try c.CommitChunk(&tbl, 1)
    defer {
        c.DecommitChunk(&tbl, 1) else {}
    }
    try bt.EnsureChunkMeta(&pool, 1)
    blk_idx: u32 = 128
    Assert(bt.TryTransitionState(blk_idx, trusted.BlockStateOldPrivate, 1, 0))
    var rec := trusted.InvalidShapeRecord
    rec.instance_type = InstanceOrdinary
    rec.inline_cap = 2
    rec.prototype = word.Null
    obj_shape := try shapes.AllocShape(rec)

    // An object with two inline slots and a 2-slot overflow store, then a second object right after the store.
    obj_size := ObjectCellSize(0, 2)
    ov_size := OverflowCellSize(2)
    obj := blk_idx *% 4096
    ov := obj +% Trunc[u32](obj_size >> 3)
    next := ov +% Trunc[u32](ov_size >> 3)
    for idx in [obj, next] {
        Assert(bt.SetStartBit(idx) && bt.CellInitWord0(&c, idx, obj_size, obj_shape, 0, cage.GcBarrier, 0))
        Assert(bt.CellInitWord1(&c, idx, obj_size, 0, if idx == obj { ov } else { 0 }))
        Assert(bt.CellStoreValue(&c, idx, obj_size, 16, word.BoxInt32(1)) && bt.CellStoreValue(&c, idx, obj_size, 24, word.Undefined))
    }
    Assert(bt.SetStartBit(ov) && bt.CellInitWord0(&c, ov, ov_size, InternalShapeOverflowStore, 0, cage.GcBarrier, 0))
    Assert(bt.CellInitWord1(&c, ov, ov_size, 0, 2))
    Assert(bt.CellStoreValue(&c, ov, ov_size, OverflowSlotOffset(0), word.BoxInt32(2)))
    Assert(bt.CellStoreValue(&c, ov, ov_size, OverflowSlotOffset(1), word.Undefined))

    v := walk.HeapView(c: &c, bt: &bt, shapes: &shapes, types: &types, open_top: 0, open_block: 0)
    hooks := cx.NoVerifyHooks
    clean := try walk.Walk(&a, &v, &hooks)
    Assert(clean.Ok() && clean.cells == 3)
    // O1: the store's slot count sizes it, so a count one too large covers the next object's start.
    Assert(bt.CellStoreRef32(&c, ov, ov_size, OffOverflowCap, 3))
    grown := try walk.Walk(&a, &v, &hooks)
    Assert(grown.fault == walk.Fault.StartInsideCell && grown.at == next)
    Assert(bt.CellStoreRef32(&c, ov, ov_size, OffOverflowCap, 2))
    // QR1: the store's slots are property slots (V7): an internal special, or an Object-tagged word naming an internal
    // layout (the store itself), is reported there although the store is an internal layout.
    for bad in [word.Uninitialized, word.EncodeObjectUnchecked(ov)] {
        Assert(bt.CellStoreValue(&c, ov, ov_size, OverflowSlotOffset(1), bad))
        r := try walk.Walk(&a, &v, &hooks)
        want := if bad == word.Uninitialized { walk.Fault.InternalSpecial } else { walk.Fault.NonObjectRef }
        Assert(r.fault == want && r.at == ov && r.failures == 1)
    }
    Assert(bt.CellStoreValue(&c, ov, ov_size, OverflowSlotOffset(1), word.Undefined))
    // The old stamp, 16, names the Boolean wrapper's instance type, no internal layout.
    Assert(bt.CellStoreShapeId(&c, ov, ov_size, 16))
    stale := try walk.Walk(&a, &v, &hooks)
    Assert(stale.fault == walk.Fault.BadShape && stale.at == ov)
}

test "L1-18 O5 HS3 distribution: a million draws spread evenly, and no low half is ever 0" {
    // 1,000,000 draws over 256 buckets of the low and the high byte: about 3906 each, standard deviation about 62.
    // Every bucket within 8 deviations (500) of the mean, so a correct generator never fails it and a skewed one does.
    secret := hash.Secret.New(0x0F1E_2D3C_4B5A_6978, 0x8796_A5B4_C3D2_E1F0)
    var st := hash.IdentityHashState.New(7, secret)
    var lo: [256]u32 = [0; 256]
    var hi: [256]u32 = [0; 256]
    for n in 0..1_000_000 {
        _ = n
        h := hash.NextIdentityHash(mut st, secret)
        Assert((h & 0xFFFF) != 0)
        lo[Cast[int](h & 0xFF)] += 1
        hi[Cast[int](h >> 24)] += 1
    }
    for b in 0..256 {
        Assert(lo[b] > 3406 && lo[b] < 4406 && hi[b] > 3406 && hi[b] < 4406)
    }
}
