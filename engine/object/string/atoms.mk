// Why: property names and interned strings require a lock-free cluster-wide table mapping string content to a single canonical flat atom.
// What: AtomTable (New, Release, Len, Find, Publish), Probe, SpanProbe, BytesProbe, Cells.SpansEqual, StrHeap.InternBytes, and StrHeap.Intern.
// How: indexes ConcurrentTable by (SipHash-1-3, collision ordinal), validates and computes flags/hashes on a public pinned candidate, and publishes via CAS.

import oct_heap.cage
import oct_heap.trusted
import oct_platform.vm
import std.simd
import tuning

// Atoms: property names interned once per cluster. The table maps a string's keyed hash (HS1) to its
// atom through `ConcurrentTable`, whose readers take no lock. The table's key is the hash and an ordinal: atoms whose
// hashes collide take ordinals 0, 1, 2, ..., so a lookup is one probe for ordinal 0 and one byte comparison, and
// further probes only on a 32-bit collision. Note: the public collector that frees
// unmarked atoms must keep each hash's ordinals dense when sweeping.

/// Initial capacity of the atom table, a power of two.
const InitialAtoms: u32 = 1024

/// The cluster's atom table (T14).
export linear struct AtomTable {
    table: trusted.ConcurrentTable[u64, u32]
}

/// The key of the atom with table hash `h` and collision ordinal `ord`: the hash in the low half, which the table masks
/// for its slot, so the key is its own hash.
AtomKey(h: u32, ord: u32): u64 {
    return u64(h) | (u64(ord) << 32)
}

/// The table's hash of a key: the key itself (its low half is already the keyed hash, HS1).
KeySelf(k: u64): u64 {
    return k
}

/// Key equality.
KeyEq(a: u64, b: u64): bool {
    return a == b
}

/// Makes an empty atom table in `pool`'s trusted space.
export AtomTable.New(pool: &trusted.TrustedPool): vm.Error!AtomTable {
    return AtomTable(table: try trusted.ConcurrentTable[u64, u32].New(pool, InitialAtoms, KeySelf, KeyEq))
}

/// Releases the table (the atoms are cells and stay where they are).
export AtomTable.Release(self, pool: &trusted.TrustedPool) {
    AtomTable(table) := self
    table.Release(pool)
}

/// The number of atoms interned.
export AtomTable.Len(&self): u32 {
    return self.table.Len()
}

/// What an atom is compared with: host bytes, or else a span of cell bytes (`span.len` is the length either way).
export view struct Probe {
    export bytes: ?[]u8
    export span: Span
}

/// A probe of a span of cell bytes.
export SpanProbe(s: Span): Probe {
    return Probe(bytes: none, span: s)
}

/// A probe of host bytes.
export BytesProbe(b: []u8): Probe from b {
    return Probe(bytes: some(b), span: Span(idx: 0, size: 0, off: 0, len: Cast[u64](b.Len())))
}

/// True when atom `atom` holds the probe's bytes.
Cells.AtomMatches(&self, atom: u32, p: &Probe): bool {
    if u64(self.ByteLen(atom)) != p.span.len {
        return false
    }
    fs := self.FlatSpan(atom)
    if b := p.bytes {
        return self.BytesEqual(atom, fs.size, OffData, b)
    }
    return self.SpansEqual(fs, p.span)
}

/// True when two spans hold the same bytes, compared in place (an atom probe for a cell string); false when HV4
/// refuses either cell.
export Cells.SpansEqual(&self, a: Span, b: Span): bool {
    x := self.SpanBytes(a) else {
        return false
    }
    y := self.SpanBytes(b) else {
        return false
    }
    return simd.Equal(x, y)
}

/// The atom holding the probe's bytes, whose table hash is `key_hash`, or none: lock-free (VH B4).
export AtomTable.Find(&self, cl: Cells, p: &Probe, key_hash: u32): ?u32 {
    var ord: u32 = 0
    for {
        k := AtomKey(key_hash, ord)
        atom := self.table.GetWithHash(k, k) else {
            return none
        }
        if cl.AtomMatches(atom, p) {
            return some(atom)
        }
        ord = ord +% 1
    }
}

/// Publishes `candidate`, a complete atom whose table hash is `key_hash`, and returns the atom of its bytes: the
/// candidate, or the atom another task published first, which the caller adopts (its candidate stays unreachable).
export AtomTable.Publish(&self, pool: &trusted.TrustedPool, cl: Cells, candidate: u32, key_hash: u32): vm.Error!u32 {
    fs := cl.FlatSpan(candidate)
    p := SpanProbe(fs)
    var ord: u32 = 0
    for {
        k := AtomKey(key_hash, ord)
        res := try self.table.InsertIfAbsentWithHash(pool, k, candidate, k)
        if res.inserted || cl.AtomMatches(res.value, &p) {
            return res.value
        }
        ord = ord +% 1
    }
}

/// T14: the atom of host bytes `b` (the lexer's and the builtins' path): found by one probe, else made public and
/// pinned and published. The bytes are validated as any host input.
export StrHeap.InternBytes(mut self, atoms: &AtomTable, b: []u8): StrError!u32 {
    info := InfoOfBytes(b, self.secret)
    key := info.Key(self.secret)
    p := BytesProbe(b)
    if found := atoms.Find(self.Cells(), &p, key) {
        return found
    }
    if !Valid(b) {
        fail InvalidWtf8
    }
    sum := Summarize(b)
    if sum.units > tuning.StringMaxUnits {
        fail StringTooLong
    }
    atom := try self.NewAtom(Cast[u64](b.Len()), sum.units, SummaryFlags(sum), info)
    fs := self.Cells().FlatSpan(atom)
    self.Cells().WriteBytes(atom, fs.size, OffData, b)
    return try self.FinishAtom(atoms, atom, key)
}

/// T14: the atom of string `idx`. A string already an atom is returned; otherwise it is flattened and hashed (T12),
/// looked up, and on a miss its bytes are copied into a new public atom. A private original then forwards to the atom
/// as a thin string, so it is never published in place.
export StrHeap.Intern(mut self, atoms: &AtomTable, idx: u32): StrError!u32 {
    s := try self.Flattened(idx)
    cl := self.Cells()
    flags := cl.Flags(s.idx)
    if (flags & FlagAtom) != 0 {
        return s.idx
    }
    // INVARIANT T11: a flattened string is flat or a slice, and both have a span.
    span := cl.SpanIn(s).Must()
    // HS1 without caching: a private original turns thin below, so a hash cached in it now would be lost.
    var info := HashInfo(field: 0, index: false)
    if (flags & FlagHash) != 0 {
        info = cl.CachedInfo(s.idx, flags)
    } else {
        info = cl.InfoOfSpan(span, self.secret)
    }
    key := info.Key(self.secret)
    p := SpanProbe(span)
    var atom: u32 = 0
    if found := atoms.Find(cl, &p, key) {
        atom = found
    } else {
        atom = try self.NewAtomFrom(atoms, span, u64(cl.Units(s.idx)), flags, info, key)
    }
    if (self.Cells().Gc(s.idx) & cage.GcPublic) == 0 {
        // The cell keeps its size (OS6): a flat string's is its span's, a slice's the fixed one.
        size: u64 = if s.form == FormFlat { span.size } else { FixedCellBytes }
        self.MakeThin(s, atom, size)
        // A rope that flattened into `s` just now forwards to the atom directly.
        if idx != s.idx && self.Cells().Form(idx) == FormThin {
            _ = self.StoreRef(idx, OffRef, atom)
        }
    }
    return atom
}

/// T14's miss path for a string: its bytes, `span`, copied into a new atom and published. An atom is permanent, so
/// its flags are exact: an ASCII flag already is (no string carries a flag its bytes do not earn, and ASCII bytes
/// are valid UTF-8), else one pass over the copy earns what a slice's inherited flags may lack.
StrHeap.NewAtomFrom(mut self, atoms: &AtomTable, span: Span, units: u64, flags: u8, info: HashInfo, key: u32): StrError!u32 {
    ascii := (flags & FlagAscii) != 0
    exact: u8 = if ascii { FlagAscii | FlagUtf8 } else { 0 }
    cand := try self.NewAtom(span.len, units, exact, info)
    out := self.Cells()
    out.CopyBytes(span.idx, span.size, span.off, cand, out.FlatSpan(cand).size, OffData, span.len)
    if !ascii {
        out.SetExactFlags(cand)
    }
    return try self.FinishAtom(atoms, cand, key)
}

/// Allocates an atom of `bytes` bytes in the cluster-owned public blocks, with its hash and flags set before
/// it can be seen (T14, HS1); its bytes are the caller's to write.
StrHeap.NewAtom(mut self, bytes: u64, units: u64, flags: u8, info: HashInfo): OutOfMemory!u32 {
    size := FlatCellSize(bytes)
    var f := flags | FlagHash | FlagAtom
    if info.index {
        f = f | FlagArrayIndex
    }
    atom := try self.AllocPublicPinned(size, FormFlat, f)
    cl := self.Cells()
    cl.InitHeader(atom, Trunc[u32](units), info.field, Trunc[u32](bytes))
    _ = cl.bt.CellStoreRef32(cl.c, atom, FixedCellBytes, OffRef, 0)
    cl.ZeroTail(atom, size)
    return atom
}

/// Completes a written atom: T13's breadcrumbs for a public string that needs them (an atom without them would break
/// T13 for good, since a public cell is never written again, so failing to allocate them fails the interning),
/// its canonical-numeric flag before publication, WTF-8 validation, then publication.
StrHeap.FinishAtom(mut self, atoms: &AtomTable, atom: u32, key: u32): StrError!u32 {
    if self.Cells().WantsCrumbs(atom) && self.BuildCrumbs(atom, true) == 0 {
        fail OutOfMemory
    }
    cl_num := self.Cells()
    is_num := cl_num.IsCanonicalNumericSpan(cl_num.FlatSpan(atom))
    cn_bits: u8 = if is_num { FlagCanonicalNumericComputed | FlagCanonicalNumeric } else { FlagCanonicalNumericComputed }
    cl_num.SetFlags(atom, cn_bits)
    self.Cells().CheckCreated(atom)
    cl := self.Cells()
    return atoms.Publish(self.pool, cl, atom, key) else {
        fail OutOfMemory
    }
}
