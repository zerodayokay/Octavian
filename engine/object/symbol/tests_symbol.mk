// Why: symbol allocation, Symbol.for/KeyForSymbol, WeakMap eligibility, well-known symbols, concurrent registry interning, and publication checks must uphold invariants.
// What: tests for symbol cells, registry round-trips, well-known symbols, 8-task SymbolRegistry publication races, and PrepareSymbolForPublish/CheckSymbolCell.
// How: drives both single-threaded invariant checks and 8-carrier concurrent SymbolRegistry.Publish races inside WithSymHeap.

import oct_base.hash
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import std.atomic
import std.runtime
import string

const SymSecret: hash.Secret = hash.Secret(k0: 0x7379_6D62_6F6C_7331, k1: 0x7379_6D62_6F6C_7332)

/// Runs `body` on a fresh heap over an arena of the system heap, with `ctx`.
WithSymHeap[C](sys: &System, body: string.HeapBody[C], ctx: mut C): string.HeapError!void {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    try string.RunOnHeap(&a, no_input[0..0], SymSecret, body, ctx)
}

/// The registry race's context: its checks, and the Io that starts its tasks.
struct RaceCx {
    ck: string.Checks
    io: Io
}

SymbolsBody(input: []u8, a: &Arena, h: mut string.StrHeap, env: &string.HeapEnv, ck: mut string.Checks): string.HeapError!void {
    _ = input
    var pinned := halo.PinnedSymbolAllocator.New(a, 1, 3)
    defer pinned.Close()
    desc := try h.NewFlat("a description".AsBytes())
    // SY1: 24 bytes, old and pinned, an identity hash from HS3's generator, the description in word 2.
    s1 := try NewSymbol(mut *h, mut pinned, env.hasher, word.EncodeStringUnchecked(desc))
    s2 := try NewSymbol(mut *h, mut pinned, env.hasher, word.Undefined)
    cl := h.Cells()
    ck.That(IsSymbol(cl, s1) && IsSymbol(cl, s2) && s1 != s2)
    ck.That((cl.Gc(s1) & cage.GcPinned) != 0 && (cl.Gc(s1) & cage.GcPublic) == 0)
    ck.That((IdentityHash(cl, s1) & 0xFFFF) != 0 && IdentityHash(cl, s1) != IdentityHash(cl, s2))
    // Word 1's high half caches the key hash, the identity hash through HS2's mix under the cluster's secret.
    for s in [s1, s2] {
        ck.That(KeyHash(cl, s) == hash.MixU32(IdentityHash(cl, s), SymSecret))
    }
    ck.That(Description(cl, s1) == word.EncodeStringUnchecked(desc) && Description(cl, s2) == word.Undefined)
    ck.That(cl.bt.GetDesc(s1 >> 12).flags & trusted.BlockFlagPinnedOnly != 0)

    // SY2: Symbol.for gives one registered symbol per key, public, described by the key's atom.
    var reg := try SymbolRegistry.New(env.pool)
    defer reg.Release(env.pool)
    key := try h.NewFlat("app.key".AsBytes())
    f1 := try SymbolFor(mut *h, env.atoms, &reg, env.hasher, key)
    key2 := try h.NewFlat("app.key".AsBytes())
    f2 := try SymbolFor(mut *h, env.atoms, &reg, env.hasher, key2)
    other := try SymbolFor(mut *h, env.atoms, &reg, env.hasher, desc)
    atom := try h.InternBytes(env.atoms, "app.key".AsBytes())
    cl2 := h.Cells()
    ck.That(f1 == f2 && f1 != other)
    ck.That((cl2.Gc(f1) & (cage.GcPublic | cage.GcPinned)) == cage.GcPublic | cage.GcPinned)
    ck.That(KeyForSymbol(cl2, f1) == word.EncodeStringUnchecked(atom) && KeyForSymbol(cl2, s1) == word.Undefined)

    // SY3: CanBeHeldWeakly holds for objects and unregistered symbols, well-known ones included, and nothing else.
    wk := try NewWellKnownSymbols(mut *h, env.atoms, env.hasher)
    cl3 := h.Cells()
    ck.That(CanBeHeldWeakly(cl3, word.EncodeSymbolUnchecked(s1)) && !CanBeHeldWeakly(cl3, word.EncodeSymbolUnchecked(f1)))
    ck.That(CanBeHeldWeakly(cl3, word.EncodeSymbolUnchecked(wk.Get(WellKnownId.Iterator))))
    ck.That(CanBeHeldWeakly(cl3, word.EncodeObjectUnchecked(s1)) && !CanBeHeldWeakly(cl3, word.BoxInt32(7)))
    ck.That(!CanBeHeldWeakly(cl3, word.EncodeStringUnchecked(desc)))

    // SY2: fifteen distinct well-known symbols, public and pinned, each described by its atom.
    for i in 0..WellKnownCount {
        s := wk.syms[i]
        ck.That((SymbolFlags(cl3, s) & FlagWellKnown) != 0 && (cl3.Gc(s) & cage.GcPublic) != 0)
        for j in 0..i {
            ck.That(wk.syms[j] != s)
        }
    }
    iter := try h.InternBytes(env.atoms, "Symbol.iterator".AsBytes())
    ck.That(Description(h.Cells(), wk.Get(WellKnownId.Iterator)) == word.EncodeStringUnchecked(iter))
    disp := try h.InternBytes(env.atoms, "Symbol.dispose".AsBytes())
    adisp := try h.InternBytes(env.atoms, "Symbol.asyncDispose".AsBytes())
    ck.That(Description(h.Cells(), wk.Get(WellKnownId.Dispose)) == word.EncodeStringUnchecked(disp))
    ck.That(Description(h.Cells(), wk.Get(WellKnownId.AsyncDispose)) == word.EncodeStringUnchecked(adisp))
}

test "L1-29 SY1 to SY3: symbol cells, Symbol.for, KeyForSymbol, CanBeHeldWeakly and the well-known symbols" (sys: &System) {
    var ck := string.Checks.New()
    try WithSymHeap(sys, SymbolsBody, mut ck)
    Assert(ck.AllHeld())
}

/// One task of the registry race: find the key's symbol or publish this task's candidate, and agree with the others.
RegistryRaceTask(reg: &SymbolRegistry, pool: &trusted.TrustedPool, atom: u32, key_hash: u32, cand: u32, out: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    var got: u32 = 0
    if found := reg.Find(atom, key_hash) {
        got = found
    } else {
        got = reg.Publish(pool, atom, key_hash, cand) else {
            // acq_rel; pairs with the acquire load after the scope joins
            _ = errors.FetchAdd(1, atomic.AcqRel)
            return
        }
    }
    // acq_rel/acquire; the first task records the symbol, every other must match it
    res := out.CompareExchange(0, got, atomic.AcqRel, atomic.Acquire)
    if !res.ok && res.value != got {
        // acq_rel; as above
        _ = errors.FetchAdd(1, atomic.AcqRel)
    }
}

RegistryRaceCarrier(d_io: Io, reg: &SymbolRegistry, pool: &trusted.TrustedPool, atom: u32, key_hash: u32, cand: u32, out: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go RegistryRaceTask(reg, pool, atom, key_hash, cand, out, errors)
    }
}

RegistryRaceBody(input: []u8, a: &Arena, h: mut string.StrHeap, env: &string.HeapEnv, rc: mut RaceCx): string.HeapError!void {
    _ = input
    _ = a
    var reg := try SymbolRegistry.New(env.pool)
    defer reg.Release(env.pool)
    atom := try h.InternBytes(env.atoms, "x".AsBytes())
    key_hash := HashOfAtom(h.Cells(), atom, h.secret)
    // Each task's candidate stands in for a symbol created and published by its own agent.
    var cands: [8]u32 = [0; 8]
    for t in 0..8 {
        cands[t] = try PublicSymbol(mut *h, env.hasher, atom, FlagRegistered)
    }
    out := atomic.Atomic[u32].New(0)
    errors := atomic.Atomic[u32].New(0)
    io := rc.io
    scope sh := io.Scope() {
        for t in 0..8 {
            sh.go RegistryRaceCarrier(runtime.Dedicated(io), &reg, env.pool, atom, key_hash, cands[t], &out, &errors)
        }
    }
    // acquire; pairs with the AcqRel operations in the tasks
    rc.ck.That(errors.Load(atomic.Acquire) == 0)
    // acquire; as above
    w := out.Load(atomic.Acquire)
    found := reg.Find(atom, key_hash) else { 0 }
    rc.ck.That(w != 0 && found == w)
    key := try h.NewFlat("x".AsBytes())
    rc.ck.That((try SymbolFor(mut *h, env.atoms, &reg, env.hasher, key)) == w)
}

test "L1-29 SY2: 8 tasks registering one key get one symbol" (sys: &System) {
    var rc := RaceCx(ck: string.Checks.New(), io: sys.io)
    try WithSymHeap(sys, RegistryRaceBody, mut rc)
    Assert(rc.ck.AllHeld())
}

PrepareSymbolBody(input: []u8, a: &Arena, h: mut string.StrHeap, env: &string.HeapEnv, ck: mut string.Checks): string.HeapError!void {
    _ = input
    var pinned := halo.PinnedSymbolAllocator.New(a, 1, 3)
    defer pinned.Close()

    l := try h.NewFlat("sym_".AsBytes())
    r := try h.NewFlat("desc".AsBytes())
    rope := try h.Concat(l, r)
    sym := try NewSymbol(mut *h, mut pinned, env.hasher, word.EncodeStringUnchecked(rope))

    try PrepareSymbolForPublish(mut *h, sym)
    desc_after := Description(h.Cells(), sym)
    ck.That(word.IsString(desc_after))
    d_idx := word.RefIndex(desc_after)
    ck.That(h.Cells().Form(d_idx) == string.FormFlat)
    ck.That(h.Cells().IsPreparedForPublish(d_idx))
    ck.That(CheckSymbolCell(h.Cells(), sym, some(SymSecret)) == cx.CheckPassed)

    // Planted SY4 violation: mark symbol public while its description is still private.
    _ = h.Cells().bt.CellFetchOrGc(h.Cells().c, sym, SymbolCellBytes, cage.GcPublic)
    ck.That(CheckSymbolCell(h.Cells(), sym, some(SymSecret)) == SY4Failed)
    _ = h.Cells().bt.CellFetchAndGc(h.Cells().c, sym, SymbolCellBytes, ~cage.GcPublic)
    ck.That(CheckSymbolCell(h.Cells(), sym, some(SymSecret)) == cx.CheckPassed)

    // Planted SY1 violation: clear GcPinned on a symbol.
    _ = h.Cells().bt.CellFetchAndGc(h.Cells().c, sym, SymbolCellBytes, ~cage.GcPinned)
    ck.That(CheckSymbolCell(h.Cells(), sym, some(SymSecret)) == SY1Failed)
    _ = h.Cells().bt.CellFetchOrGc(h.Cells().c, sym, SymbolCellBytes, cage.GcPinned)
}

test "L6-05 SY4: PrepareSymbolForPublish flattens description and CheckSymbolCell enforces SY1/SY4" (sys: &System) {
    var ck := string.Checks.New()
    try WithSymHeap(sys, PrepareSymbolBody, mut ck)
    Assert(ck.AllHeld())
}
