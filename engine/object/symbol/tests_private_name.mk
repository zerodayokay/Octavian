// Why: private names must stay pinned and distinct across class evaluations and serve as strong roots in agent-local shapes across nursery GC.
// What: tests for NewPrivateName identity/flags and agent-local shape private-key retention across minor/full GC.
// How: allocates objects with agent-local private shapes in nursery/old space, runs collection with a ShapeSpace root visitor, and checks clean walks.

import cell
import oct_base.hash
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.walk
import oct_heap.word
import oct_platform.vm
import shape
import string

// RT1): the objects move, their shapes and the pinned keys do not.

const NameSecret: hash.Secret = hash.Secret(k0: 0x7072_6976_6E61_6D31, k1: 0x7072_6976_6E61_6D32)

PrivateNamesBody(input: []u8, a: &Arena, h: mut string.StrHeap, env: &string.HeapEnv, ck: mut string.Checks): string.HeapError!void {
    _ = input
    var pinned := halo.PinnedSymbolAllocator.New(a, 1, 3)
    defer pinned.Close()
    atom := try h.InternBytes(env.atoms, "#x".AsBytes())
    // PN1: each evaluation of a class body makes its names afresh: one description, two distinct names.
    n1 := try NewPrivateName(mut *h, mut pinned, env.hasher, atom)
    n2 := try NewPrivateName(mut *h, mut pinned, env.hasher, atom)
    sym := try NewSymbol(mut *h, mut pinned, env.hasher, word.EncodeStringUnchecked(atom))
    cl := h.Cells()
    ck.That(n1 != n2 && IsPrivateName(cl, n1) && IsPrivateName(cl, n2) && !IsPrivateName(cl, sym))
    ck.That(IdentityHash(cl, n1) != IdentityHash(cl, n2))
    for n in [n1, n2] {
        // SY1's layout: a symbol-form cell, old, pinned and private, in a pinned-only block, its key hash cached.
        ck.That(IsSymbol(cl, n) && (cl.Gc(n) & (cage.GcPinned | cage.GcPublic)) == cage.GcPinned)
        ck.That((cl.bt.GetDesc(n >> 12).flags & trusted.BlockFlagPinnedOnly) != 0)
        ck.That(Description(cl, n) == word.EncodeStringUnchecked(atom))
        ck.That(KeyHash(cl, n) == hash.MixU32(IdentityHash(cl, n), NameSecret))
        ck.That((SymbolFlags(cl, n) & (FlagRegistered | FlagWellKnown)) == 0)
    }
}

test "L3-08 PN1: private names are fresh, pinned, private symbol-form cells described by their atom" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var ck := string.Checks.New()
    var no_input: [1]u8 = [0]
    try string.RunOnHeap(&a, no_input[0..0], NameSecret, PrivateNamesBody, mut ck)
    Assert(ck.AllHeld())
}

/// The test's two handle roots (RT1).
struct NameRoots {
    words: [2]word.Value
}

impl halo.RootSource for NameRoots {
    RangeCount(&self): u32 {
        return 1
    }

    RangeLen(&self, r: u32): u32 {
        _ = r
        return 2
    }

    RangeKind(&self, r: u32): halo.RootKind {
        _ = r
        return halo.RootKind.Handles
    }

    LoadRoot(&self, n: u32): word.Value {
        return self.words[Cast[int](halo.RootIndex(n) & 1)]
    }

    StoreRoot(mut self, n: u32, w: word.Value) {
        self.words[Cast[int](halo.RootIndex(n) & 1)] = w
    }

    RewriteIndexes(mut self, fw: &halo.Forwarding) {
        _ = fw
    }
}

/// A private name described by an atom of `text`, made through a string heap over the test's parts.
NewNameOn(
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    agent_cx: mut cx.Cx,
    nursery: mut halo.Nursery,
    old: mut halo.OldAllocator,
    large: mut halo.LargeAllocator,
    public: mut halo.PublicBlockAllocator,
    bctx: mut barrier.BarrierContext,
    state: &halo.AgentObjectState,
    atoms: &string.AtomTable,
    pinned: mut halo.PinnedSymbolAllocator,
    hasher: &cell.AgentHashGen,
): string.HeapError!u32 {
    var h := string.StrHeap(c: c, tbl: tbl, pool: pool, bt: mut *bt, chunks: mut *chunks, agent_cx: mut *agent_cx, nursery: mut *nursery, old: mut *old, large: mut *large, public: mut *public, bctx: mut *bctx, state: state, secret: NameSecret)
    atom := try h.InternBytes(atoms, "#secret".AsBytes())
    return try NewPrivateName(mut h, mut *pinned, hasher, atom)
}

/// A 32-byte nursery object of shape `sid` (two inline slots, no internal words), word 1 empty, both slots `fill`.
NewObj(c: &cage.Cage, tbl: &vm.ReservationTable, pool: &trusted.TrustedPool, bt: mut trusted.BlockTable, chunks: mut halo.ChunkPool, agent_cx: mut cx.Cx, n: mut halo.Nursery, sid: u32, fill: word.Value): ?u32 {
    idx := n.AllocCell(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, ObjBytes, sid, 0, 0, none) else {
        return none
    }
    if !bt.CellInitWord1(c, idx, ObjBytes, 0, 0) || !bt.CellStoreValue(c, idx, ObjBytes, 16, fill) || !bt.CellStoreValue(c, idx, ObjBytes, 24, fill) {
        return none
    }
    return some(idx)
}

/// An object of 0 internal words and 2 inline slots (O1, O7).
const ObjBytes: u64 = 32

test "L3-08 S12: an agent-local shape keyed by a private name keeps its owner and its pinned key over a nursery collection" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 16_777_216)
    ts_base := ts.Base()
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(8192, 128)
    defer bt.Release(&pool)
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try string.RegisterTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(&a, 1, 3)
    defer large.Close()
    var public := halo.PublicBlockAllocator.New(&a, 3)
    defer public.Close()
    var pinned := halo.PinnedSymbolAllocator.New(&a, 1, 3)
    defer pinned.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var talloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer {
        _ = talloc.Release()
    }
    var state := try halo.AgentObjectState.New(&talloc, ts_base, 1, 0, mut agent_cx)
    defer state.Release(mut agent_cx)
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    hasher := cell.AgentHashGen.New(&state, 1, NameSecret)
    var agent := try shape.AgentShapes.New(&talloc, &state, 1)
    defer agent.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    // The collection's old-space cycle and the agent's private large allocator.
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }

    name := try NewNameOn(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, mut n, mut old, mut large, mut public, mut bctx, &state, &atoms, mut pinned, &hasher)
    cl := string.Cells(c: &c, bt: &bt)
    name_hash := KeyHash(cl, name)
    desc := Description(cl, name)
    // `class C { #secret = {} }` on a plain object: the field's shape is the agent's (S12), the value a nursery object.
    root := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(shape.InstanceOrdinary, 1, 2, 0, 0, 0))
    add := try ss.AddPrivate(&agent, root, name, name_hash, shape.PrivateKind.Field, false)
    Assert(add.fault == shape.PrivateFault.None && ss.GetShape(add.shape).owner == 1)
    val := NewObj(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, mut n, root, word.Undefined).Must()
    obj := NewObj(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, mut n, add.shape, word.Undefined).Must()
    slot_off := shape.ResolveSlot(&ss.GetShape(add.shape), add.slot).inline_byte_offset
    Assert(bt.CellStoreValue(&c, obj, ObjBytes, slot_off, word.EncodeObjectUnchecked(val)))
    var src := NameRoots(words: [word.EncodeObjectUnchecked(obj), word.Undefined])

    var p := halo.NurseryParts(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: ss.Table(), types: &types), state: some(&state), cycle: mut cyc, large: mut lg)
    var r := halo.NurseryRoots[NameRoots](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)
    stats := try n.Collect(&a, mut p, mut r)

    // Both objects were copied (NU3): the root and the private field's slot name the copies.
    obj2 := word.RefIndex(src.words[0])
    Assert(stats.copied == 2 && obj2 != obj)
    Assert(bt.CellLoadShapeId(&c, obj2, ObjBytes) == add.shape)
    // The shape did not move or change owner, and its private lookup still gives the slot, which names the moved value.
    Assert(ss.GetShape(add.shape).owner == 1 && ss.FindPrivate(add.shape, name, name_hash).slot == add.slot)
    val2 := word.RefIndex(bt.CellLoadValue(&c, obj2, ObjBytes, slot_off))
    Assert(val2 != val && bt.CellLoadShapeId(&c, val2, ObjBytes) == root)
    // The key is pinned and old: same index, same cell (S12, S13), and the agent's shapes still hold it (RT1).
    cl2 := string.Cells(c: &c, bt: &bt)
    Assert(IsPrivateName(cl2, name) && (cl2.Gc(name) & cage.GcPinned) != 0)
    Assert(KeyHash(cl2, name) == name_hash && Description(cl2, name) == desc)
    var held := HeldKeys(name: name, seen: 0)
    ss.VisitAgentKeys[HeldKeys](1, mut held)
    Assert(held.seen == 1)
    // HV1's cell walk is clean: every cell's shape (the agent-local one included) sizes it (O1).
    hooks := cx.NoVerifyHooks
    v := walk.HeapView(c: &c, bt: &bt, shapes: ss.Table(), types: &types, open_top: n.OpenTop(&agent_cx), open_block: n.OpenBlock())
    rep := try walk.Walk(&a, &v, &hooks)
    Assert(rep.Ok())
}

/// Counts how often VisitAgentKeys hands it `name`.
struct HeldKeys {
    name: u32
    seen: u32
}

impl shape.AgentKeyVisitor for HeldKeys {
    Key(mut self, key: u32) {
        if key == self.name {
            self.seen = self.seen +% 1
        }
    }
}
