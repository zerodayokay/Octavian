// Why: string tests and fuzzers need a single-agent string heap fixture and a charCodeAt fuzz target checked against a UTF-16 reference.
// What: HeapEnv, HeapError, HeapBody, Checks, RunOnHeap, and FuzzCharCodeAt.
// How: builds a cage, nursery, old/large/public allocators, and AtomTable inside RunOnHeap and compares CharCodeAt across random WTF-8 splits and concatenations.

import cell
import oct_base.hash
import oct_heap.barrier
import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
import oct_platform.vm
import std.mem

// The `charCodeAt` fuzz target and the one-agent heap it and
// the string tests run on.

/// What a body on a fresh heap gets besides the heap: the cluster's atom table and its pool, the agent's
/// identity-hash generator (HS3), and the agent's poke token beside the heap's Cx.
export view struct HeapEnv {
    export atoms: &AtomTable
    export pool: &trusted.TrustedPool
    export hasher: &cell.AgentHashGen
    export pk: trusted.AgentPoke
}

/// What a body on a fresh heap fails with: the heap's own errors and those of the strings it makes.
export type HeapError = vm.Error | StrError

/// A body run on a fresh heap: the input, the arena, the heap, the rest of its environment, and the caller's context
/// (a test's checks and, for a test that starts tasks, its Io, which no module below the API layer holds: CS5).
export type HeapBody[C] = fn([]u8, &Arena, mut StrHeap, &HeapEnv, mut C): HeapError!void

/// The checks a body on a fresh heap records: a body is a helper, not a test block, so it holds no panic site
/// (CS12); its caller asserts that none failed. `first` numbers the first failed check, for a debugger.
export struct Checks {
    failed: u32
    first: u32
    seen: u32
}

/// No check recorded yet.
export Checks.New(): Checks {
    return Checks(failed: 0, first: 0, seen: 0)
}

/// Records one check.
export Checks.That(mut self, ok: bool) {
    self.seen = self.seen +% 1
    if !ok {
        if self.failed == 0 {
            self.first = self.seen
        }
        self.failed = self.failed +% 1
    }
}

/// True when at least one check ran and every one held: a body that returned before its checks fails too.
export Checks.AllHeld(&self): bool {
    return self.failed == 0 && self.seen > 0
}

/// Builds a one-agent heap at L1 (a cage, trusted space, the block table, the agent's block, one nursery block wired to
/// the agent's `Cx`, the large and public allocators, the barrier, the object-state record, the identity-hash generator and an
/// atom table) over `a`, runs `body` on it with `input` and `ctx`, and releases everything.
export RunOnHeap[C](a: &Arena, input: []u8, secret: hash.Secret, body: HeapBody[C], ctx: mut C): HeapError!void {
    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(a, mut tbl, 1, 16_777_216)
    ts_base := ts.Base()
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(8192, 128)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(a, 1, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(a, 1, 3)
    defer large.Close()
    var public := halo.PublicBlockAllocator.New(a, 3)
    defer public.Close()
    var blk := try trusted.AgentBlock.NewUnpublished()
    defer {
        _ = blk.Free()
    }
    var views := blk.Split()
    pk := views.AgentPoke()
    agent_cx := views.CxMut()
    agent_cx.cage_base = c.ObjBase()
    // The agent's nursery, unattached (no frame loop collects here): strings take fresh blocks, objects are old.
    var nursery := halo.Nursery.New(a, 1)
    defer {
        _ = nursery.Release(&c, &tbl, mut bt, mut chunks, mut *agent_cx, none)
    }
    var talloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer {
        _ = talloc.Release()
    }
    var state := try halo.AgentObjectState.New(&talloc, ts_base, 1, 0, mut *agent_cx)
    defer state.Release(mut *agent_cx)
    var bctx := try barrier.BarrierContext.New(a, &pool, mut *agent_cx)
    defer bctx.Release()
    var atoms := try AtomTable.New(&pool)
    defer atoms.Release(&pool)
    hasher := cell.AgentHashGen.New(&state, 1, secret)
    var h := StrHeap(
        c: &c,
        tbl: &tbl,
        pool: &pool,
        bt: mut bt,
        chunks: mut chunks,
        agent_cx: mut *agent_cx,
        nursery: mut nursery,
        old: mut old,
        large: mut large,
        public: mut public,
        bctx: mut bctx,
        state: &state,
        secret: secret,
    )
    env := HeapEnv(atoms: &atoms, pool: &pool, hasher: &hasher, pk: pk)
    try body(input, a, mut h, &env, ctx)
}

/// The most UTF-16 units one input makes: 6 KiB of WTF-8 at most, so every cell fits the nursery block.
const FuzzMaxUnits: int = 2048

/// The fixed heap under one input's arena (the reservation tables and the allocators' lists).
const FuzzHeapBytes: int = 262_144

/// The secret the target hashes with; hashing is not under test here.
const FuzzSecret: hash.Secret = hash.Secret(k0: 0x6368_6172_436F_6465, k1: 0x4174_4655_5A5A_4552)

/// Fuzz target body of `charCodeAt`: the input's byte pairs are UTF-16 units, the reference;
/// their canonical WTF-8 (adjacent high and low surrogates as one pair, T5) becomes a string, as one flat string or,
/// by the first byte, a rope of two parts, a slice, or a substring the input cuts (`FuzzString`). `charCodeAt` at
/// every index in order and then at the indexes the input names must give the reference's unit, and none past the
/// end; no input reaches a panic otherwise.
export FuzzCharCodeAt(data: []u8) {
    if data.Len() < 3 {
        return
    }
    var scratch: [FuzzHeapBytes]u8 = [0; FuzzHeapBytes]
    fh := mem.FixedHeap.New(mut scratch[0..FuzzHeapBytes])
    var a := Arena.NewIn(fh.Alloc()) else {
        return
    }
    defer a.Free()
    var ck := Checks.New()
    // A full heap ends the input early: its checks so far stand.
    RunOnHeap(&a, data, FuzzSecret, CharCodeAtBody, mut ck) else {}
    // INVARIANT T13: charCodeAt agrees with the UTF-16 reference at every index, and gives no unit past the end.
    Assert(ck.failed == 0)
}

/// One input against the reference, each comparison a check in `ck`.
CharCodeAtBody(data: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = a
    _ = env
    var units: [FuzzMaxUnits]u16 = [0; FuzzMaxUnits]
    n := FuzzUnits(data[1..data.Len()], mut units[0..FuzzMaxUnits])
    var bytes: [3 * FuzzMaxUnits + 8]u8 = [0; 3 * FuzzMaxUnits + 8]
    made := FuzzString(mut *h, data, units[0..n], mut bytes[0..3 * FuzzMaxUnits + 8]) else {
        return
    }
    s := made.s
    ref := units[made.from..made.to]
    m := ref.Len()
    // Sequential access walks the cursor; then the input's own indexes jump through the breadcrumbs.
    for i in 0..m {
        ck.That(UnitIs(try h.CharCodeAt(s, Cast[u64](i)), ref[i]))
    }
    ck.That((try h.CharCodeAt(s, Cast[u64](m))).IsNone())
    var k := 1
    for k + 1 < data.Len() {
        i := ((Cast[int](data[k]) << 8) | Cast[int](data[k + 1])) % (m + 1)
        got := try h.CharCodeAt(s, Cast[u64](i))
        ck.That(if i < m { UnitIs(got, ref[i]) } else { got.IsNone() })
        k += 2
    }
}

/// True when `got` is the unit `want`.
UnitIs(got: ?u16, want: u16): bool {
    if u := got {
        return u == want
    }
    return false
}

/// Reads UTF-16 units from byte pairs, mostly ASCII and Latin, sometimes any unit (surrogates included), into `out`;
/// returns how many.
FuzzUnits(b: []u8, out: mut []u16): int {
    var n := 0
    var i := 0
    for i + 1 < b.Len() && n < out.Len() {
        x := (u16(b[i]) << 8) | u16(b[i + 1])
        sel := b[i] >> 5
        out[n] = if sel < 3 { x & 0x7F } else if sel < 5 { 0x80 + (x & 0x77F) } else { x }
        n += 1
        i += 2
    }
    return n
}

/// The canonical WTF-8 of `units` (T9: a high surrogate followed by a low one is the pair's four bytes), into `out`;
/// returns the byte count.
EncodeUnits(units: []u16, out: mut []u8): int {
    var n := 0
    var i := 0
    for i < units.Len() {
        u := u32(units[i])
        if u >= 0xD800 && u < 0xDC00 && i + 1 < units.Len() && units[i + 1] >= 0xDC00 && units[i + 1] < 0xE000 {
            cp := 0x10000 + ((u - 0xD800) << 10) + (u32(units[i + 1]) - 0xDC00)
            out[n] = Trunc[u8](0xF0 | (cp >> 18))
            out[n + 1] = Trunc[u8](0x80 | ((cp >> 12) & 0x3F))
            out[n + 2] = Trunc[u8](0x80 | ((cp >> 6) & 0x3F))
            out[n + 3] = Trunc[u8](0x80 | (cp & 0x3F))
            n += 4
            i += 2
            continue
        }
        if u < 0x80 {
            out[n] = Trunc[u8](u)
            n += 1
        } else if u < 0x800 {
            out[n] = Trunc[u8](0xC0 | (u >> 6))
            out[n + 1] = Trunc[u8](0x80 | (u & 0x3F))
            n += 2
        } else {
            out[n] = Trunc[u8](0xE0 | (u >> 12))
            out[n + 1] = Trunc[u8](0x80 | ((u >> 6) & 0x3F))
            out[n + 2] = Trunc[u8](0x80 | (u & 0x3F))
            n += 3
        }
        i += 1
    }
    return n
}

/// The string under test and the reference units it holds, `units[from..to]`.
struct FuzzMade {
    s: u32
    from: int
    to: int
}

/// Makes the string under test from `units`, by `data[0]`: flat (mode 0), a rope of the two halves (mode 1: the cut
/// may split a pair, which the concatenation rejoins, T5), a slice of a longer flat string (mode 2), or the substring
/// between units `data[1]` and `data[2]` name (mode 3: either end may cut a pair, T11, and the range may be empty).
/// None when the heap is full.
FuzzString(h: mut StrHeap, data: []u8, units: []u16, bytes: mut []u8): ?FuzzMade {
    n := units.Len()
    m := data[0] % 4
    if m == 1 && n >= 2 {
        half := n / 2
        k1 := EncodeUnits(units[0..half], mut bytes[0..bytes.Len()])
        left := h.NewFlat(bytes[0..k1]) else {
            return none
        }
        k2 := EncodeUnits(units[half..n], mut bytes[0..bytes.Len()])
        right := h.NewFlat(bytes[0..k2]) else {
            return none
        }
        r := h.Concat(left, right) else {
            return none
        }
        return some(FuzzMade(s: r, from: 0, to: n))
    }
    if m == 2 {
        // Two ASCII units on either side, so the slice's ends are byte boundaries and the units are the reference's.
        bytes[0] = 0x3C
        bytes[1] = 0x3C
        k := EncodeUnits(units, mut bytes[2..bytes.Len() - 2])
        bytes[2 + k] = 0x3E
        bytes[3 + k] = 0x3E
        whole := h.NewFlat(bytes[0..k + 4]) else {
            return none
        }
        r := h.Substring(whole, 2, Cast[u64](n) + 2) else {
            return none
        }
        return some(FuzzMade(s: r, from: 0, to: n))
    }
    k := EncodeUnits(units, mut bytes[0..bytes.Len()])
    whole := h.NewFlat(bytes[0..k]) else {
        return none
    }
    if m == 3 {
        from := Cast[int](data[1]) % (n + 1)
        to := from + Cast[int](data[2]) % (n + 1 - from)
        r := h.Substring(whole, Cast[u64](from), Cast[u64](to)) else {
            return none
        }
        return some(FuzzMade(s: r, from: from, to: to))
    }
    return some(FuzzMade(s: whole, from: 0, to: n))
}
