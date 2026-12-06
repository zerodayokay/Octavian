// Why: atom interning must deduplicate identical byte strings across threads, preserve slice parents, and hash host and cell bytes identically.
// What: tests for AtomTable interning, collision-probe comparisons, slice parent interning, multi-secret SipHash differences, large >8 KiB atoms, and 8-task concurrent interning.
// How: runs inside RunOnHeap and spawns 8 parallel tasks interning overlapping string sets.

import oct_base.hash
import oct_heap.cage
import oct_heap.cx
import oct_heap.trusted
import std.atomic
import std.runtime

/// A second cluster's secret.
const OtherSecret: hash.Secret = hash.Secret(k0: 0x1111_2222_3333_4444, k1: 0x5555_6666_7777_8888)

AtomsBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    atoms := env.atoms
    foo := try h.InternBytes(atoms, "foo".AsBytes())
    cl := h.Cells()
    flags := cl.Flags(foo)
    ck.That(cl.Form(foo) == FormFlat && (flags & (FlagAtom | FlagHash | FlagAscii | FlagUtf8)) == FlagAtom | FlagHash | FlagAscii | FlagUtf8)
    ck.That((cl.Gc(foo) & (cage.GcPublic | cage.GcPinned)) == cage.GcPublic | cage.GcPinned)
    ck.That(cl.HashField(foo) == HashBytes("foo".AsBytes(), TestSecret))
    // The same bytes intern to the same atom, from host bytes or from a string, and the string forwards to it.
    again := try h.InternBytes(atoms, "foo".AsBytes())
    s := try h.NewFlat("foo".AsBytes())
    via := try h.Intern(atoms, s)
    ck.That(again == foo && via == foo && atoms.Len() == 1)
    ck.That(h.Cells().Form(s) == FormThin && h.Cells().Ref(s) == foo && (try h.Intern(atoms, s)) == foo)
    // A rope interns through its flat form, which then forwards to the atom too.
    var buf: [40]u8 = [0; 40]
    for i in 0..40 {
        buf[i] = Trunc[u8](0x41 + i % 20)
    }
    left := try h.NewFlat(buf[0..20])
    right := try h.NewFlat(buf[20..40])
    r := try h.Concat(left, right)
    ck.That(h.Cells().Form(r) == FormRope)
    ra := try h.Intern(atoms, r)
    ck.That((try h.InternBytes(atoms, buf[0..40])) == ra && atoms.Len() == 2)
    ck.That(h.Cells().Unthin(r) == ra)

    // The array-index flag: canonical decimal integers in [0, 2^32 - 2] cache their value (HS1).
    for txt in ["0", "123", "4294967294"] {
        x := try h.InternBytes(atoms, txt.AsBytes())
        ck.That((h.Cells().Flags(x) & FlagArrayIndex) != 0)
    }
    ck.That(h.Cells().HashField((try h.InternBytes(atoms, "123".AsBytes()))) == 123)
    for txt in ["01", "-1", "4294967295", "1.5", ""] {
        x := try h.InternBytes(atoms, txt.AsBytes())
        ck.That((h.Cells().Flags(x) & FlagArrayIndex) == 0)
    }
    // A non-ASCII atom past one stride is public with its breadcrumbs (T13), and indexes like any string.
    var wide: [400]u8 = [0; 400]
    for i in 0..200 {
        wide[2 * i] = 0xD0
        wide[2 * i + 1] = Trunc[u8](0x90 + i % 32)
    }
    w := try h.InternBytes(atoms, wide[0..400])
    ck.That((h.Cells().Flags(w) & FlagHasIndex) != 0 && UnitIs(try h.CharCodeAt(w, 150), Trunc[u16](0x410 + 150 % 32)))
    for x in [foo, ra, w] {
        ck.That(CheckString(h.Cells(), x, some(TestSecret)) == cx.CheckPassed)
    }

    // T14's check: an atom that lost its pin, and a private string claiming to be an atom.
    cl2 := h.Cells()
    _ = cl2.bt.CellFetchAndGc(cl2.c, foo, FixedCellBytes, ~cage.GcPinned)
    ck.That(CheckString(cl2, foo, none) == T14Failed)
    _ = cl2.bt.CellFetchOrGc(cl2.c, foo, FixedCellBytes, cage.GcPinned)
    ck.That(CheckString(cl2, foo, none) == cx.CheckPassed)
    p := try h.NewFlat("private".AsBytes())
    h.Cells().SetFlags(p, FlagAtom | FlagHash)
    ck.That(CheckString(h.Cells(), p, none) == T14Failed)
    // HS1's half of T14's check: a cached hash that is not the hash of the bytes under the cluster's secret.
    _ = h.Cells().bt.CellStoreRef32(h.Cells().c, w, FixedCellBytes, OffHash, h.Cells().HashField(w) ^ 1)
    ck.That(CheckString(h.Cells(), w, some(TestSecret)) == T14Failed)
}

test "L1-29 T14 and HS1: atoms, the array-index flag, the cached hash and T14's check" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, AtomsBody))
}

ProbeCompareBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    _ = env
    // The atom probe's compare: equal bytes, and a difference in a whole word or in the partial last word, from an
    // aligned start and from an unaligned one.
    var probe: [20]u8 = [0; 20]
    for i in 0..20 {
        probe[i] = Trunc[u8](0x41 + i)
    }
    e := try h.NewFlat(probe[0..20])
    cl := h.Cells()
    fs := cl.FlatSpan(e)
    ck.That(cl.BytesEqual(e, fs.size, OffData, probe[0..20]) && cl.BytesEqual(e, fs.size, OffData +% 3, probe[3..20]))
    for at in [0, 9, 19] {
        probe[at] = probe[at] ^ 1
        ck.That(!cl.BytesEqual(e, fs.size, OffData, probe[0..20]))
        if at >= 3 {
            ck.That(!cl.BytesEqual(e, fs.size, OffData +% 3, probe[3..20]))
        }
        probe[at] = probe[at] ^ 1
    }
    // The cell-to-cell compare (a cell string's probe, `SpansEqual`): equal spans, a span from an unaligned start
    // against a flat copy of its bytes, and a difference in a whole word or in the partial last word.
    f := try h.NewFlat(probe[0..20])
    g := try h.NewFlat(probe[3..20])
    for at in [0, 9, 19] {
        probe[at] = probe[at] ^ 1
        d := try h.NewFlat(probe[0..20])
        probe[at] = probe[at] ^ 1
        cd := h.Cells()
        ck.That(!cd.SpansEqual(cd.FlatSpan(e), cd.FlatSpan(d)))
    }
    c2 := h.Cells()
    ck.That(c2.SpansEqual(c2.FlatSpan(e), c2.FlatSpan(f)) && !c2.SpansEqual(c2.FlatSpan(e), c2.FlatSpan(g)))
    ck.That(c2.SpansEqual(Span(idx: e, size: fs.size, off: OffData +% 3, len: 17), c2.FlatSpan(g)))
}

test "L1-29 T14: the atom probe's compares find every differing byte" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, ProbeCompareBody))
}

SecretsBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    _ = env
    s := try h.NewFlat("the same key".AsBytes())
    t := try h.NewFlat("the same key".AsBytes())
    first := try h.HashOf(s)
    ck.That(h.Cells().HashField(s) == first.field && (h.Cells().Flags(s) & FlagHash) != 0)
    // A second cluster's secret gives the same string another cached hash (HS1).
    h.secret = OtherSecret
    second := try h.HashOf(t)
    ck.That(second.field != first.field && h.Cells().HashField(t) == second.field)
    ck.That(second.field == HashBytes("the same key".AsBytes(), OtherSecret))
}

InternedParentBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    // A slice whose parent is interned afterwards reads the atom's bytes: the parent's own cell is thin now (T14).
    var buf: [100]u8 = [0; 100]
    for i in 0..100 {
        buf[i] = Trunc[u8](0x61 + i % 26)
    }
    s := try h.NewFlat(buf[0..100])
    sl := try h.Substring(s, 0, 50)
    atom := try h.Intern(env.atoms, s)
    ck.That(h.Cells().Form(s) == FormThin && h.Cells().Ref(s) == atom)
    ck.That((try HoldsBytes(mut *h, sl, buf[0..50])) && UnitIs(try h.CharCodeAt(sl, 49), u16(buf[49])))
    ck.That(CheckString(h.Cells(), sl, none) == cx.CheckPassed)
}

test "L1-29 T14: a slice whose parent is interned afterwards still reads its bytes" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, InternedParentBody))
}

test "L1-29 HS1: two secrets give one string different cached hashes" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, SecretsBody))
}

LongHashBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    // HS1 is one SipHash-1-3 call over the bytes at every length: a cell's bytes are hashed in place,
    // so host bytes and the same bytes in a cell hash alike, and `InternBytes` and `Intern` reach one atom.
    var big: [12000]u8 = [0; 12000]
    for i in 0..12000 {
        big[i] = Trunc[u8](0x61 + (i * 7) % 26)
    }
    for n in [4096, 4097, 5000, 12000] {
        s := try h.NewFlat(big[0..n])
        ck.That((try h.HashOf(s)).field == HashBytes(big[0..n], TestSecret))
        ck.That(HashBytes(big[0..n], TestSecret) == hash.Sip13Bytes(big[0..n], TestSecret))
    }
    ck.That(HashBytes(big[0..4097], TestSecret) != HashBytes(big[0..4096], TestSecret))
    // An atom past 8 KiB is a public large cell, found again by its bytes and by a cell's.
    atom := try h.InternBytes(env.atoms, big[0..12000])
    ck.That((h.Cells().Gc(atom) & (cage.GcPublic | cage.GcLarge)) == (cage.GcPublic | cage.GcLarge))
    twin := try h.NewFlat(big[0..12000])
    ck.That((try h.Intern(env.atoms, twin)) == atom && (try h.InternBytes(env.atoms, big[0..12000])) == atom)
}

test "L1-29 HS1: host bytes and cell bytes hash alike in one call at every length; an atom past 8 KiB" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, LongHashBody))
}

/// Strings each of the 8 tasks interns.
const RaceStrings: int = 16

/// One task of the interning race: each string's atom is found, or the task publishes its own candidate and adopts
/// whichever won (T14).
AtomRaceTask(atoms: &AtomTable, pool: &trusted.TrustedPool, cl: Cells, task: int, cands: &[128]u32, keys: &[RaceStrings]u32, out: &[RaceStrings]atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    for j in 0..RaceStrings {
        cand := cands[task * RaceStrings + j]
        p := SpanProbe(cl.FlatSpan(cand))
        var got: u32 = 0
        if found := atoms.Find(cl, &p, keys[j]) {
            got = found
        } else {
            got = atoms.Publish(pool, cl, cand, keys[j]) else {
                // acq_rel; pairs with the acquire load after the scope joins
                _ = errors.FetchAdd(1, atomic.AcqRel)
                return
            }
        }
        // acq_rel/acquire; the first task to finish string j records its atom, every other task must match it
        res := out[j].CompareExchange(0, got, atomic.AcqRel, atomic.Acquire)
        if !res.ok && res.value != got {
            // acq_rel; pairs with the acquire load after the scope joins
            _ = errors.FetchAdd(1, atomic.AcqRel)
        }
    }
}

AtomRaceCarrier(d_io: Io, atoms: &AtomTable, pool: &trusted.TrustedPool, cl: Cells, task: int, cands: &[128]u32, keys: &[RaceStrings]u32, out: &[RaceStrings]atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go AtomRaceTask(atoms, pool, cl, task, cands, keys, out, errors)
    }
}

/// A race body's context: its checks, and the Io that starts its tasks.
struct RaceCx {
    ck: Checks
    io: Io
}

RaceBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, rc: mut RaceCx): HeapError!void {
    _ = input
    _ = a
    // Each task's candidates stand in for atoms made in public blocks;
    // agent makes them all, and the tasks race only on the table.
    var cands: [128]u32 = [0; 128]
    var keys: [RaceStrings]u32 = [0; RaceStrings]
    var text: [8]u8 = [0x6B, 0x65, 0x79, 0x2D, 0x30, 0x30, 0, 0]
    for j in 0..RaceStrings {
        text[4] = Trunc[u8](0x41 + j)
        info := InfoOfBytes(text[0..6], h.secret)
        keys[j] = info.Key(h.secret)
        for t in 0..8 {
            cand := try h.NewAtom(6, 6, FlagAscii | FlagUtf8, info)
            h.Cells().WriteBytes(cand, FixedCellBytes, OffData, text[0..6])
            cands[t * RaceStrings + j] = cand
        }
    }
    var out: [RaceStrings]atomic.Atomic[u32] = [
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
    ]
    errors := atomic.Atomic[u32].New(0)
    io := rc.io
    cl := h.Cells()
    scope sh := io.Scope() {
        for t in 0..8 {
            sh.go AtomRaceCarrier(runtime.Dedicated(io), env.atoms, env.pool, cl, t, &cands, &keys, &out, &errors)
        }
    }
    // acquire; pairs with the AcqRel FetchAdd in the tasks
    rc.ck.That(errors.Load(atomic.Acquire) == 0)
    rc.ck.That(env.atoms.Len() == Cast[u32](RaceStrings))
    for j in 0..RaceStrings {
        // acquire; pairs with the tasks' AcqRel compare-exchange
        w := out[j].Load(atomic.Acquire)
        p := SpanProbe(cl.FlatSpan(cands[j]))
        found := env.atoms.Find(cl, &p, keys[j]) else { 0 }
        rc.ck.That(w != 0 && found == w)
    }
}

test "L1-29 T14: 8 tasks interning the same strings get one atom each" (sys: &System) {
    var rc := RaceCx(ck: Checks.New(), io: sys.io)
    try WithContext(sys, TestSecret, RaceBody, mut rc)
    Assert(rc.ck.AllHeld())
}
