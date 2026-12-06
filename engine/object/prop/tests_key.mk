// Why: ToPropertyKey, number-key caching, array-index boundary parsing, and shape operations over real atoms and symbols must behave identically to spec.
// What: tests for index boundaries, canonical numeric strings, number-key cache hits/evictions across atom growth, string-form key conversion, and S11-S14 shape ops with real atoms/symbols.
// How: runs inside string.RunOnHeap using CellKeys to connect real interned atoms and symbols to ShapeSpace transitions and lookups.

import oct_base.hash
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import shape
import std.build
import string
import symbol

// panic site (CS12): they return errors or record checks, and the test block asserts.

/// A fresh one-agent heap's body, recording into the tests' checks.
type KeyBody = string.HeapBody[Checks]

/// Runs `body` on a fresh one-agent heap with the tests' secret; true when it recorded checks and every one held.
WithStrings(sys: &System, body: KeyBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var ck := NoChecks
    try string.RunOnHeap(&a, no_input[0..0], SecretA, body, mut ck)
    return ck.failed == 0 && ck.seen > 0
}

/// The atom of `b`.
AtomOf(h: mut string.StrHeap, atoms: &string.AtomTable, b: str): string.StrError!u32 {
    return try h.InternBytes(atoms, b.AsBytes())
}

/// A private flat string of `b` (not interned).
FlatOf(h: mut string.StrHeap, b: str): string.StrError!u32 {
    return try h.NewFlat(b.AsBytes())
}

/// A named key no atom has: what a check compares against when a conversion gave no key.
const NoNamedKey: PropKey = PropKey(word: word.Undefined, hash: 0, private_cell: false)

/// The named key `key` holds, or NoNamedKey when `key` is an index.
NamedOf(key: PropertyKey): PropKey {
    return match key {
        .Index(i) {
            _ = i
            NoNamedKey
        }
        .Named(k) { k }
    }
}

/// True when `key` is index `want`.
IndexIs(key: PropertyKey, want: u32): bool {
    return match key {
        .Index(i) { i == want }
        .Named(k) {
            _ = k
            false
        }
    }
}

/// True when `key` is a named key.
IsNamed(key: PropertyKey): bool {
    return match key {
        .Index(i) {
            _ = i
            false
        }
        .Named(k) {
            _ = k
            true
        }
    }
}

/// True when `x` holds `want`.
SomeIs(x: ?u32, want: u32): bool {
    v := x else {
        return false
    }
    return v == want
}

/// True when lookup result `d` found a descriptor at slot `want`.
SlotIs(d: ?shape.PropertyDescriptor, want: u32): bool {
    p := d else {
        return false
    }
    return p.slot == want
}

/// True when lookup result `d` found key `key`'s descriptor at slot `want`.
FoundAt(d: ?shape.PropertyDescriptor, key: u32, want: u32): bool {
    p := d else {
        return false
    }
    return p.key == key && p.slot == want
}

/// NaN, as the tests' numbers.
Nan(): f64 {
    return f64.FromBits(0x7FF8_0000_0000_0000)
}

/// +Infinity.
Inf(): f64 {
    return f64.FromBits(0x7FF0_0000_0000_0000)
}

/// ToPropertyKey of primitive `v`; NoNamedKey when it gives none, so the check that follows fails.
KeyOf(h: mut string.StrHeap, atoms: &string.AtomTable, v: word.Value): string.StrError!PropertyKey {
    k := try ToPropertyKey(h, atoms, v)
    return k else {
        return PropertyKey.Named(k: NoNamedKey)
    }
}

/// ToPropertyKey of a fresh private flat string of `b`.
StrKeyOf(h: mut string.StrHeap, atoms: &string.AtomTable, b: str): string.StrError!PropertyKey {
    return try KeyOf(h, atoms, word.EncodeStringUnchecked(try FlatOf(h, b)))
}

/// True when `k` is the named key of atom `atom`.
IsAtomKey(h: &string.StrHeap, k: PropertyKey, atom: u32): bool {
    n := NamedOf(k)
    return n.word == word.EncodeStringUnchecked(atom) && n.hash == h.Cells().HashField(atom) && !n.private_cell
}

/// True when `v`'s key is the atom of `b`.
KeyIsAtom(h: mut string.StrHeap, atoms: &string.AtomTable, v: word.Value, b: str): string.StrError!bool {
    k := try KeyOf(h, atoms, v)
    return IsAtomKey(&*h, k, try AtomOf(h, atoms, b))
}

/// PR1 on numbers: the index range is [0, 2^32 - 2], integral, and -0 is 0.
NumberIndexChecks(ck: mut Checks) {
    ck.That(SomeIs(ArrayIndexOfNumber(0.0), 0) && SomeIs(ArrayIndexOfNumber(-0.0), 0))
    ck.That(SomeIs(ArrayIndexOfNumber(4294967294.0), 0xFFFF_FFFE) && ArrayIndexOfNumber(4294967295.0).IsNone())
    ck.That(ArrayIndexOfNumber(-1.0).IsNone() && ArrayIndexOfNumber(1.5).IsNone() && ArrayIndexOfNumber(4294967294.5).IsNone())
    ck.That(ArrayIndexOfNumber(Nan()).IsNone() && ArrayIndexOfNumber(Inf()).IsNone() && ArrayIndexOfNumber(-Inf()).IsNone())
}

/// PR1 on strings at the boundary: "4294967295" is the number's named key, "4294967294" an index split with no atom
/// made, and "-0", "01", "00" and the like are names, never index 0 or 1.
StringBoundaryChecks(h: mut string.StrHeap, atoms: &string.AtomTable, ck: mut Checks): string.StrError!void {
    // o[4294967295] and o["4294967295"] are one named property: one atom, one hash.
    big := try KeyOf(h, atoms, word.Box(4294967295.0))
    big_s := try StrKeyOf(h, atoms, "4294967295")
    ck.That(IsNamed(big) && IsAtomKey(&*h, big, try AtomOf(h, atoms, "4294967295")))
    ck.That(NamedOf(big).word == NamedOf(big_s).word && NamedOf(big).hash == NamedOf(big_s).hash)
    n_atoms := atoms.Len()
    ck.That(IndexIs(try StrKeyOf(h, atoms, "4294967294"), 0xFFFF_FFFE) && atoms.Len() == n_atoms)
    for txt in ["-0", "01", "00", "007", "+1", "1.0", " 1"] {
        k := try StrKeyOf(h, atoms, txt)
        ck.That(IsNamed(k) && IsAtomKey(&*h, k, try AtomOf(h, atoms, txt)))
    }
    // An array-index string whose hash is cached gives its index without interning (HS1's flag bit 4).
    five := try FlatOf(h, "5")
    _ = try h.HashOf(five)
    before := atoms.Len()
    ck.That(IndexIs(try StringPropertyKey(h, atoms, five), 5) && atoms.Len() == before)
    ck.That(IndexIs(try KeyOf(h, atoms, word.EncodeStringUnchecked(try AtomOf(h, atoms, "6"))), 6))
}

/// Canonical numeric strings: a number's key is the atom of Number::toString, and int32 and double forms agree.
NumberNameChecks(h: mut string.StrHeap, atoms: &string.AtomTable, ck: mut Checks): string.StrError!void {
    ck.That(try KeyIsAtom(h, atoms, word.Box(1.5), "1.5"))
    ck.That(!(try KeyIsAtom(h, atoms, word.Box(1.5), "1.50")))
    ck.That(try KeyIsAtom(h, atoms, word.Box(1e21), "1e+21"))
    ck.That(try KeyIsAtom(h, atoms, word.Box(1e-7), "1e-7"))
    ck.That(try KeyIsAtom(h, atoms, word.Box(0.000001), "0.000001"))
    ck.That(try KeyIsAtom(h, atoms, word.Box(Nan()), "NaN"))
    ck.That(try KeyIsAtom(h, atoms, word.Box(-Inf()), "-Infinity"))
    ck.That((try KeyIsAtom(h, atoms, word.BoxInt32(-5), "-5")) && (try KeyIsAtom(h, atoms, word.Box(-5.0), "-5")))
    ck.That(try KeyIsAtom(h, atoms, word.Box(4294967296.0), "4294967296"))
    // The other primitives are their names; an Object or a BigInt is the caller's to convert first.
    ck.That(try KeyIsAtom(h, atoms, word.Undefined, "undefined"))
    ck.That(try KeyIsAtom(h, atoms, word.Null, "null"))
    ck.That(try KeyIsAtom(h, atoms, word.True, "true"))
    ck.That(try KeyIsAtom(h, atoms, word.False, "false"))
    ck.That((try ToPropertyKey(h, atoms, word.EncodeObjectUnchecked(1))).IsNone())
    ck.That((try ToPropertyKey(h, atoms, word.EncodeBigIntUnchecked(1))).IsNone())
}

/// PR1 at its boundaries: 2^32 - 2 is an index and 2^32 - 1 a named key equal to the string's, -0 is index 0 but
/// "-0" a name, leading zeros make names, a number's key is the atom of its canonical string, and a symbol is itself.
BoundaryBody(input: []u8, a: &Arena, h: mut string.StrHeap, env: &string.HeapEnv, ck: mut Checks): string.HeapError!void {
    _ = input
    atoms := env.atoms
    NumberIndexChecks(ck)
    ck.That(IndexIs(try KeyOf(h, atoms, word.Box(4294967294.0)), 0xFFFF_FFFE))
    ck.That(IndexIs(try KeyOf(h, atoms, word.Box(-0.0)), 0) && IndexIs(try KeyOf(h, atoms, word.BoxInt32(7)), 7))
    try StringBoundaryChecks(h, atoms, ck)
    try NumberNameChecks(h, atoms, ck)

    // Symbols are themselves, hashed by HS2's keyed mix; a registered symbol is public, Symbol()'s private (S12).
    var registry := try symbol.SymbolRegistry.New(env.pool)
    defer registry.Release(env.pool)
    reg := try symbol.SymbolFor(h, atoms, &registry, env.hasher, try FlatOf(h, "k"))
    var pinned := halo.PinnedSymbolAllocator.New(a, 1, 3)
    defer pinned.Close()
    own := try symbol.NewSymbol(h, mut pinned, env.hasher, word.Undefined)
    rk := NamedOf(try KeyOf(h, atoms, word.EncodeSymbolUnchecked(reg)))
    ok := NamedOf(try KeyOf(h, atoms, word.EncodeSymbolUnchecked(own)))
    cl := h.Cells()
    ck.That(rk.word == word.EncodeSymbolUnchecked(reg) && !rk.private_cell && rk.hash == hash.MixU32(symbol.IdentityHash(cl, reg), SecretA))
    ck.That(ok.word == word.EncodeSymbolUnchecked(own) && ok.private_cell && ok.hash == hash.MixU32(symbol.IdentityHash(cl, own), SecretA))
}

test "L1-19 PR1: keys at the index boundary, canonical numeric strings, -0 and leading zeros" (sys: &System) {
    Assert(try WithStrings(sys, BoundaryBody))
}

/// A non-index number other than `x` whose double falls in `x`'s slot of the number-key cache.
SlotMate(x: f64): f64 {
    slot := NumKeySlot(word.Box(x))
    var k: f64 = 1.0
    for NumKeySlot(word.Box(-k - 0.25)) != slot {
        k = k + 1.0
    }
    return -k - 0.25
}

/// True when `x`'s key is the named key of atom `atom`.
NumIsAtom(h: mut string.StrHeap, atoms: &string.AtomTable, x: f64, atom: u32): string.StrError!bool {
    return IsAtomKey(&*h, try NumberPropertyKey(h, atoms, x), atom)
}

/// Exercises the number-key cache: a conversion fills the number's slot, a hit answers from the slot alone, a
/// number sharing the slot evicts it, and the first number then converts correctly again; indexes never touch it.
NumKeyCacheBody(input: []u8, a: &Arena, h: mut string.StrHeap, env: &string.HeapEnv, ck: mut Checks): string.HeapError!void {
    _ = input
    _ = a
    atoms := env.atoms
    // The slot mix keeps exactly the record's 256 entries.
    ck.That((u64(1) << (64 - NumKeySlotShift)) == u64(halo.NumKeyCacheEntries))
    x := 1.5
    xa := try AtomOf(h, atoms, "1.5")
    bits := word.Box(x)
    slot := NumKeySlot(bits)
    ck.That(h.state.GetNumKeyCache(slot).num_bits == 0)
    // A miss converts and fills the slot with the packed atom and hash.
    ck.That(try NumIsAtom(h, atoms, x, xa))
    e := h.state.GetNumKeyCache(slot)
    ck.That(e.num_bits == bits && UnpackNumKey(e.str_word).word == word.EncodeStringUnchecked(xa))
    // A hit reads only the slot: a planted entry is what comes back, with no atom made and no cell allocated.
    planted := try AtomOf(h, atoms, "planted")
    pk := PropKey(word: word.EncodeStringUnchecked(planted), hash: h.Cells().HashField(planted), private_cell: false)
    ck.That(h.state.SetNumKeyCache(slot, bits, PackNumKey(&pk)))
    n_atoms := atoms.Len()
    top := h.agent_cx.alloc_top
    ck.That(try NumIsAtom(h, atoms, x, planted))
    ck.That(atoms.Len() == n_atoms && h.agent_cx.alloc_top == top)
    // Eviction: a number sharing the slot replaces the entry; the first number then misses and converts afresh.
    y := SlotMate(x)
    ck.That(y != x && NumKeySlot(word.Box(y)) == slot)
    yk := try NumberPropertyKey(h, atoms, y)
    ck.That(h.state.GetNumKeyCache(slot).num_bits == word.Box(y) && NamedOf(yk).word != word.EncodeStringUnchecked(planted))
    ck.That((try NumIsAtom(h, atoms, x, xa)) && h.state.GetNumKeyCache(slot).num_bits == bits)
    ck.That(try NumIsAtom(h, atoms, y, word.RefIndex(NamedOf(yk).word)))
    // Every NaN is one key in one slot (V1); an index never reads or writes the cache.
    na := try NumberPropertyKey(h, atoms, f64.FromBits(0x7FF8_0000_0000_0001))
    ck.That(IsAtomKey(&*h, na, try AtomOf(h, atoms, "NaN")))
    ck.That(h.state.GetNumKeyCache(NumKeySlot(word.CanonicalNaN)).num_bits == word.CanonicalNaN)
    seven := word.Box(7.0)
    ck.That(IndexIs(try NumberPropertyKey(h, atoms, 7.0), 7) && h.state.GetNumKeyCache(NumKeySlot(seven)).num_bits != seven)
}

test "L1-19 PR1: the number-key cache hits from its slot, evicts on a shared slot and reconverts" (sys: &System) {
    Assert(try WithStrings(sys, NumKeyCacheBody))
}

/// Atoms interned between filling an entry and hitting it: twice the atom table's first capacity, so it grows.
const GrowAtoms: int = 2048

/// Tests the number-key cache across an atom table growth: atoms never move while live, so an entry
/// made before the growth hits after it, with no atom made, and names the atom a fresh conversion of its string finds.
NumKeyGrowthBody(input: []u8, a: &Arena, h: mut string.StrHeap, env: &string.HeapEnv, ck: mut Checks): string.HeapError!void {
    _ = input
    _ = a
    atoms := env.atoms
    first := NamedOf(try NumberPropertyKey(h, atoms, -2.5))
    before := atoms.Len()
    // "g" and four letters a to p: distinct names, none an index or a number's string.
    var name: [5]u8 = [0x67, 0, 0, 0, 0]
    for i in 0..GrowAtoms {
        for d in 0..4 {
            name[1 + d] = 0x61 + Trunc[u8]((i >> (12 - 4 * d)) & 0xF)
        }
        _ = try h.InternBytes(atoms, name[0..5])
    }
    ck.That(atoms.Len() == before + Trunc[u32](GrowAtoms))
    n := atoms.Len()
    hit := try NumberPropertyKey(h, atoms, -2.5)
    ck.That(atoms.Len() == n && NamedOf(hit).word == first.word && NamedOf(hit).hash == first.hash)
    ck.That(IsAtomKey(&*h, hit, try AtomOf(h, atoms, "-2.5")) && atoms.Len() == n)
}

test "L1-19 PR1: a number-key cache entry stays right across an atom table growth" (sys: &System) {
    Assert(try WithStrings(sys, NumKeyGrowthBody))
}

/// The atoms the reruns name properties by.
const KeyNames: [12]str = ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l"]

/// Test keys as real cells: twelve atoms "a" to "l", then two registered symbols, a registered
/// symbol described "a" (not the atom "a") and a `Symbol()`, private (S12).
const RerunCount: int = 16

/// Rerun key `i` (0 to 15) as a value word: the first twelve are atoms, the rest symbols.
RerunWord(cells: &[RerunCount]u32, i: int): word.Value {
    if i < 12 {
        return word.EncodeStringUnchecked(cells[i])
    }
    return word.EncodeSymbolUnchecked(cells[i])
}

/// Makes the rerun keys' cells.
RerunCells(h: mut string.StrHeap, env: &string.HeapEnv, registry: &symbol.SymbolRegistry, pinned: mut halo.PinnedSymbolAllocator): string.HeapError![RerunCount]u32 {
    var cells: [RerunCount]u32 = [0; RerunCount]
    for i in 0..12 {
        cells[i] = try AtomOf(h, env.atoms, KeyNames[i])
    }
    cells[12] = try symbol.SymbolFor(h, env.atoms, registry, env.hasher, try FlatOf(h, "s1"))
    cells[13] = try symbol.SymbolFor(h, env.atoms, registry, env.hasher, try FlatOf(h, "s2"))
    cells[14] = try symbol.SymbolFor(h, env.atoms, registry, env.hasher, try FlatOf(h, "a"))
    cells[15] = try symbol.NewSymbol(h, mut *pinned, env.hasher, word.Undefined)
    return cells
}

/// The runtime's conversion and the descriptor-side KeySource agree on every rerun key: `conv` holds ToPropertyKey's
/// keys, and CellKeys gives the same word, hash and private bit, and the same word alone (S13, S14, S18 all build from
/// CellKeys and probe with ToPropertyKey's keys).
KeysAgree(ck: mut Checks, cl: string.Cells, keys: &CellKeys, cells: &[RerunCount]u32, conv: &[RerunCount]PropKey) {
    for i in 0..RerunCount {
        k := keys.Key(cl, cells[i])
        ck.That(k.word == conv[i].word && k.hash == conv[i].hash && k.private_cell == conv[i].private_cell)
        ck.That(keys.Word(cl, cells[i]) == conv[i].word && conv[i].word == RerunWord(cells, i))
    }
    ck.That(conv[15].private_cell && !conv[0].private_cell && !conv[12].private_cell)
}

/// S13 with an atom and a symbol: two branches from one shape, the first appends and the second copies, each sees only
/// its own descriptors, a symbol described "a" is not the atom "a", and the check finds a planted descriptor.
S13Rerun(ck: mut Checks, ss: &shape.ShapeSpace, cl: string.Cells, keys: &CellKeys, cells: &[RerunCount]u32, conv: &[RerunCount]PropKey, root: u32): string.HeapError!void {
    ctx := ss.VerifyCtx()
    ka := conv[0]
    kb := conv[1]
    ks := conv[12]
    sa := try ss.AddDataProperty(root, ka.Index(), shape.AttrDefaultData)
    sb := try ss.AddDataProperty(sa, kb.Index(), shape.AttrDefaultData)
    sc := try ss.AddDataProperty(sa, ks.Index(), shape.AttrDefaultData)
    ck.That(ss.GetShape(sb).descriptors.Token() == ss.GetShape(sa).descriptors.Token())
    ck.That(ss.GetShape(sc).descriptors.Token() != ss.GetShape(sa).descriptors.Token())
    for s in [sa, sb, sc] {
        ck.That(shape.VerifyShapeS13Hook(ctx, s) == cx.CheckPassed)
    }
    rb := ss.GetShape(sb)
    rc := ss.GetShape(sc)
    ck.That(SlotIs(LookupKey[CellKeys](ss, cl, keys, sb, &rb, kb), 1) && LookupKey[CellKeys](ss, cl, keys, sb, &rb, ks).IsNone())
    ck.That(SlotIs(LookupKey[CellKeys](ss, cl, keys, sc, &rc, ks), 1) && LookupKey[CellKeys](ss, cl, keys, sc, &rc, kb).IsNone())
    ck.That(LookupKey[CellKeys](ss, cl, keys, sb, &rb, conv[14]).IsNone() && SlotIs(LookupKey[CellKeys](ss, cl, keys, sb, &rb, ka), 0))
    if build.Profile != build.ProfileKind.Release {
        ck.That(ss.PlantDescriptorForTest(sb, 1, shape.PackDescriptor(cells[11], shape.AttrDefaultData, 1)))
        ck.That(shape.VerifyShapeS13Hook(ctx, sb) == shape.S13Failed)
    }
}

/// True when shape `s`'s lookup of `k` reports, beside its result, that no own-key table is published yet (R7).
NeedsTable(ss: &shape.ShapeSpace, s: u32, k: PropKey): bool {
    rec := ss.GetShape(s)
    return ss.LookupOwn(s, &rec, k.Index(), k.hash).no_table
}

/// S14 with ten atoms and two symbols: the shape has no own-key table until its first lookup through this layer, which
/// builds it from CellKeys' hashes; then every key ToPropertyKey gives is found at its slot, through this layer and
/// through the shape layer's probe of the table alone. The shape layer's lookup says "no table yet" exactly until then,
/// and never at 8 properties or fewer.
S14Rerun(ck: mut Checks, ss: &shape.ShapeSpace, cl: string.Cells, keys: &CellKeys, conv: &[RerunCount]PropKey, root: u32): string.HeapError!void {
    var chain: [12]PropKey = [conv[0]; 12]
    for i in 0..10 {
        chain[i] = conv[i + 2]
    }
    chain[10] = conv[12]
    chain[11] = conv[13]
    var cur := root
    for i in 0..12 {
        cur = try ss.AddDataProperty(cur, chain[i].Index(), shape.AttrDefaultData)
        ck.That(NeedsTable(ss, cur, chain[i]) == (i >= 8))
    }
    rcur := ss.GetShape(cur)
    ck.That(!ss.HasOwnKeyTable(cur) && shape.VerifyShapeS13Hook(ss.VerifyCtx(), cur) == cx.CheckPassed)
    ck.That(SlotIs(LookupKey[CellKeys](ss, cl, keys, cur, &rcur, chain[11]), 11) && ss.HasOwnKeyTable(cur))
    ck.That(!NeedsTable(ss, cur, chain[0]))
    for i in 0..12 {
        ck.That(FoundAt(LookupKey[CellKeys](ss, cl, keys, cur, &rcur, chain[i]), chain[i].Index(), Trunc[u32](i)))
        ck.That(SlotIs(ss.LookupProperty(cur, chain[i].Index(), chain[i].hash), Trunc[u32](i)))
    }
    ck.That(LookupKey[CellKeys](ss, cl, keys, cur, &rcur, conv[0]).IsNone() && LookupKey[CellKeys](ss, cl, keys, cur, &rcur, conv[14]).IsNone())
}

/// S11 with atoms and symbols: a parent's first edge is inline and more make a hash table, and the same parent and key
/// always give the same child (S2's interning), for each public rerun key.
S11Rerun(ck: mut Checks, ss: &shape.ShapeSpace, conv: &[RerunCount]PropKey): string.HeapError!void {
    root := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(shape.InstanceOrdinary, 1, 4, 0, 0, 0))
    first := try ss.AddDataProperty(root, conv[0].Index(), shape.AttrDefaultData)
    ck.That(!ss.Table().HasTransitionTable(root))
    var kids: [15]u32 = [0; 15]
    for i in 0..15 {
        kids[i] = try ss.AddDataProperty(root, conv[i].Index(), shape.AttrDefaultData)
    }
    ck.That(kids[0] == first && ss.Table().HasTransitionTable(root))
    for i in 0..15 {
        e := trusted.ShapeEdge(kind: shape.EdgeAddData, attrs: shape.AttrDefaultData, key: u64(conv[i].Index()))
        ck.That(SomeIs(ss.LookupTransition(none, root, e, false), kids[i]))
        ck.That((try ss.AddDataProperty(root, conv[i].Index(), shape.AttrDefaultData)) == kids[i])
    }
}

/// S12: an edge keyed by a private symbol needs the agent, and its child is the agent's, found by the same key.
S12Rerun(ck: mut Checks, ss: &shape.ShapeSpace, cl: string.Cells, keys: &CellKeys, conv: &[RerunCount]PropKey, state: &halo.AgentObjectState, pool: &trusted.TrustedPool, root: u32): string.HeapError!void {
    kp := conv[15]
    edge := trusted.ShapeEdge(kind: shape.EdgeAddData, attrs: shape.AttrDefaultData, key: u64(kp.Index()))
    var needs_agent := false
    _ = ss.Transition(none, root, edge, kp.private_cell) else { needs_agent = true }
    ck.That(needs_agent)
    var talloc := trusted.AgentTrustedAlloc.New(pool, 262_144)
    defer {
        _ = talloc.Release()
    }
    var agent := try shape.AgentShapes.New(&talloc, state, 1)
    defer agent.Release()
    sp := try ss.Transition(some(&agent), root, edge, kp.private_cell)
    rp := ss.GetShape(sp)
    ck.That(rp.owner == 1 && SlotIs(LookupKey[CellKeys](ss, cl, keys, sp, &rp, kp), 0))
}

/// Exercises shape transitions, descriptors, and lookups with atoms and symbols as keys.
ShapeKeysBody(input: []u8, a: &Arena, h: mut string.StrHeap, env: &string.HeapEnv, ck: mut Checks): string.HeapError!void {
    _ = input
    var registry := try symbol.SymbolRegistry.New(env.pool)
    defer registry.Release(env.pool)
    var pinned := halo.PinnedSymbolAllocator.New(a, 1, 3)
    defer pinned.Close()
    cells := try RerunCells(h, env, &registry, mut pinned)
    var conv: [RerunCount]PropKey = [NoNamedKey; RerunCount]
    for i in 0..RerunCount {
        conv[i] = NamedOf(try KeyOf(h, env.atoms, RerunWord(&cells, i)))
    }
    keys := CellKeys(secret: h.secret)
    KeysAgree(ck, h.Cells(), &keys, &cells, &conv)
    var ss_store := trusted.ClusterTrustedAlloc.New(env.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(env.pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    root := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(shape.InstanceOrdinary, 1, 8, 0, 0, 0))
    try S13Rerun(ck, &ss, h.Cells(), &keys, &cells, &conv, root)
    try S14Rerun(ck, &ss, h.Cells(), &keys, &conv, root)
    try S11Rerun(ck, &ss, &conv)
    try S12Rerun(ck, &ss, h.Cells(), &keys, &conv, h.state, env.pool, root)
}

test "L1-19 S11 to S14 with atoms and symbols as keys: interning, branches, own-key tables on first lookup, private symbols" (sys: &System) {
    Assert(try WithStrings(sys, ShapeKeysBody))
}

/// 40 ASCII bytes, the parts of the rope and slice cases (both forms need at least 32 bytes, T11).
const LongName: str = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMN"

/// True when string `s`'s key is the named key of atom `atom`.
StrIsAtom(h: mut string.StrHeap, atoms: &string.AtomTable, s: u32, atom: u32): string.StrError!bool {
    return IsAtomKey(&*h, try StringPropertyKey(h, atoms, s), atom)
}

/// PR1 over every string form: a converted private string forwards to its atom and converts again with no interning;
/// an index string splits with no atom made, and one interned by another path keeps its index; a rope and a slice give
/// their bytes' atom.
StringFormsBody(input: []u8, a: &Arena, h: mut string.StrHeap, env: &string.HeapEnv, ck: mut Checks): string.HeapError!void {
    _ = input
    _ = a
    atoms := env.atoms
    foo := try FlatOf(h, "foo")
    k1 := try StringPropertyKey(h, atoms, foo)
    n := atoms.Len()
    ck.That(h.Cells().Form(foo) == string.FormThin)
    k2 := try StringPropertyKey(h, atoms, foo)
    ck.That(NamedOf(k1).word == NamedOf(k2).word && NamedOf(k1).hash == NamedOf(k2).hash && atoms.Len() == n)
    ck.That(IsAtomKey(&*h, k2, try AtomOf(h, atoms, "foo")))
    // A name already hashed interns with the hash it holds, and its key carries that hash, the atom's own.
    // The key is taken first, so the conversion makes the atom (the atom's bytes are found after).
    bar := try FlatOf(h, "bar")
    _ = try h.HashOf(bar)
    kbar := try StringPropertyKey(h, atoms, bar)
    ck.That(IsAtomKey(&*h, kbar, try AtomOf(h, atoms, "bar")))
    // An index string not hashed yet splits with no atom made: it is hashed in place (HS1's flag bit 4) and stays
    // flat, so converting it again reads its flags alone.
    i9 := try FlatOf(h, "9")
    n9 := atoms.Len()
    ck.That(IndexIs(try StringPropertyKey(h, atoms, i9), 9) && atoms.Len() == n9)
    both := string.FlagHash | string.FlagArrayIndex
    ck.That(h.Cells().Form(i9) == string.FormFlat && (h.Cells().Flags(i9) & both) == both)
    ck.That(IndexIs(try StringPropertyKey(h, atoms, i9), 9) && atoms.Len() == n9)
    // Hashed, then interned by Symbol.for (thin, its flags and cached index kept): still its index.
    i42 := try FlatOf(h, "42")
    _ = try h.HashOf(i42)
    var registry := try symbol.SymbolRegistry.New(env.pool)
    defer registry.Release(env.pool)
    _ = try symbol.SymbolFor(h, atoms, &registry, env.hasher, i42)
    ck.That(h.Cells().Form(i42) == string.FormThin)
    ck.That(IndexIs(try StringPropertyKey(h, atoms, i42), 42))
    // A rope and a slice: the atom of their bytes, and the rope converts again in one hop.
    whole := try AtomOf(h, atoms, LongName)
    rope := try h.Concat(try FlatOf(h, "abcdefghijklmnopqrst"), try FlatOf(h, "uvwxyzABCDEFGHIJKLMN"))
    ck.That(h.Cells().Form(rope) == string.FormRope)
    ck.That(try StrIsAtom(h, atoms, rope, whole))
    ck.That(try StrIsAtom(h, atoms, rope, whole))
    padded := try FlatOf(h, "<<abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMN>>")
    slice := try h.Substring(padded, 2, 42)
    ck.That(h.Cells().Form(slice) == string.FormSlice)
    ck.That(try StrIsAtom(h, atoms, slice, whole))
}

test "L1-19 PR1: strings convert in every form: thin after interning, hashed indexes, ropes and slices" (sys: &System) {
    Assert(try WithStrings(sys, StringFormsBody))
}
