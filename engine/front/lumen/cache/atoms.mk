// Why: cached bytecode must not retain session- or agent-specific atom IDs across compilations.
//
// What: AtomLookup, AtomInterner, MapAtomLookup (New, Put, FromUnit), and LumaWriter (New, Seal).
//
// How: normalizes every atom reference in a CodeRecord to dense cache ordinals 0..M-1 when sealing a
// LUMA cache entry and remaps those ordinals back into the target agent's atom table on load.

import lumen
import oct_base.bits
import prism
import std.hash
import std.simd

// Atom table encoding and remapping for `LUMA` bytecode cache entries ensures cached bytecode never retains stale agent/cluster-specific atom IDs across
// sessions. Every atom reference across a CodeRecord (`name_atom`, `names`, `ConstTag.Atom`,
// `GlobalDecls`, `ScopeDesc`, `ClassBlueprint`, `StructBlueprint`, `SwitchTable` `SwitchStr`, and
// `ImportCell`) is normalized to dense cache ordinals `0..M-1` on store and re-interned into the
// target agent's atom table on load.

const OffAtomSecLen: int = 80
const AtomHeaderBytes: int = 84

/// Read-only lookup translating a writer's live atom ID into its WTF-8 byte slice.
export interface AtomLookup {
    /// Returns the WTF-8 bytes of `atom`, or none when `atom` is absent / `ImageNoAtom`.
    BytesOf(&self, atom: u32): ?[]u8 from self
}

/// Target-side atom interner called when loading a `LUMA` cache entry into a session/cluster.
export interface AtomInterner {
    /// Interns WTF-8 `bytes` into the loading agent's atom table and returns its target atom ID.
    Intern(mut self, bytes: []u8): OutOfMemory!u32
}

/// Ready-to-use `AtomLookup` built from a `prism.ParseUnit` + `lumen.AtomMap` (plus extra entries
/// like `env.names.length`). Copies atom slices into `a` so it outlives `unit` if needed.
export view struct MapAtomLookup {
    a: &Arena
    by_id: Map[u32, []u8]
}

/// Creates an empty `MapAtomLookup` backed by arena `a`.
export MapAtomLookup.New(a: &Arena): MapAtomLookup from a {
    return MapAtomLookup(a: a, by_id: Map[u32, []u8].New(a))
}

/// Registers mapping `atom_id -> bytes` (copied into `self.a`). Ignores `ImageNoAtom`.
export MapAtomLookup.Put(mut self, atom_id: u32, bytes: []u8): OutOfMemory!void {
    if atom_id == lumen.ImageNoAtom {
        return
    }
    if self.by_id.Has(&atom_id) {
        return
    }
    dup := try self.a.Slice[u8](bytes.Len())
    for i in 0..bytes.Len() {
        dup[i] = bytes[i]
    }
    try self.by_id.Set(atom_id, dup[..])
}

/// Populates a `MapAtomLookup` from all atoms, string literals, and template quasis of `unit`
/// under `map` (including `map.length -> "length"` when mapped).
export MapAtomLookup.FromUnit(a: &Arena, unit: &prism.ParseUnit, map: &lumen.AtomMap): OutOfMemory!MapAtomLookup from a {
    var lk := MapAtomLookup.New(a)
    n := unit.atoms.Count()
    for i in 1..n {
        pa := Trunc[u32](Cast[u64](i))
        try lk.Put(map.Of(pa), unit.atoms.Name(pa).AsBytes())
    }
    lits := unit.lits.strings.Items()
    for i in 0..lits.Len() {
        aid := map.String(Trunc[u32](i))
        if aid != lumen.ImageNoAtom {
            try lk.Put(aid, lits[i].cooked)
        }
    }
    qs := unit.lits.quasis.Items()
    for i in 0..qs.Len() {
        if c := qs[i].cooked {
            aid := map.Quasi(Trunc[u32](i))
            if aid != lumen.ImageNoAtom {
                try lk.Put(aid, c)
            }
        }
    }
    if map.length != lumen.ImageNoAtom && map.length != 0 {
        try lk.Put(map.length, "length".AsBytes())
    }
    if map.prototype != lumen.ImageNoAtom && map.prototype != 0 {
        try lk.Put(map.prototype, "prototype".AsBytes())
    }
    if map.done != lumen.ImageNoAtom && map.done != 0 {
        try lk.Put(map.done, "done".AsBytes())
    }
    if map.value != lumen.ImageNoAtom && map.value != 0 {
        try lk.Put(map.value, "value".AsBytes())
    }
    if map.throw_atom != lumen.ImageNoAtom && map.throw_atom != 0 {
        try lk.Put(map.throw_atom, "throw".AsBytes())
    }
    if map.return_atom != lumen.ImageNoAtom && map.return_atom != 0 {
        try lk.Put(map.return_atom, "return".AsBytes())
    }
    if map.default_atom != lumen.ImageNoAtom && map.default_atom != 0 {
        try lk.Put(map.default_atom, "default".AsBytes())
    }
    return lk
}

impl AtomLookup for MapAtomLookup {
    BytesOf(&self, atom: u32): ?[]u8 from self {
        if b := self.by_id.Get(&atom) {
            return some(*b)
        }
        return none
    }
}

/// Accumulates deduplicated WTF-8 atom strings into dense cache ordinals `0..M-1`.
export view struct AtomTableBuilder {
    a: &Arena
    atoms: List[[]u8]
    // Fast cache: writer atom ID -> cache ordinal.
    id_to_ord: Map[u32, u32]
    // Hash-bucket head index by 64-bit hash of WTF-8 bytes (chained via `next` array).
    buckets: Map[u64, u32]
    next: List[i32]
}

/// Creates an empty `AtomTableBuilder` backed by arena `a`.
export AtomTableBuilder.New(a: &Arena): AtomTableBuilder from a {
    return AtomTableBuilder(
        a: a,
        atoms: List[[]u8].New(a),
        id_to_ord: Map[u32, u32].New(a),
        buckets: Map[u64, u32].New(a),
        next: List[i32].New(a),
    )
}

// Debug verification needs the same portable remap as execution, but
// its temporary ordinal table need not modify the running cluster.
impl AtomInterner for AtomTableBuilder {
    Intern(mut self, bytes: []u8): OutOfMemory!u32 {
        return try self.InternBytes(bytes)
    }
}

// 64-bit FNV-1a hash for deterministic deduplication of atom WTF-8 byte slices.
HashBytes64(b: []u8): u64 {
    var h: u64 = 0xCBF2_9CE4_8422_2325
    for x in b {
        h ^= u64(x)
        h = h *% 0x0000_0100_0000_01B3
    }
    return h
}

/// Interns `bytes` into the cache atom table, returning its dense ordinal `0..M-1`.
export AtomTableBuilder.InternBytes(mut self, bytes: []u8): OutOfMemory!u32 {
    h := HashBytes64(bytes)
    if head := self.buckets.Get(&h) {
        var cur := Trunc[i32](*head)
        for cur >= 0 {
            if simd.Equal(self.atoms.Items()[int(cur)], bytes) {
                return Trunc[u32](cur)
            }
            cur = self.next.Items()[int(cur)]
        }
    }
    dup := try self.a.Slice[u8](bytes.Len())
    for i in 0..bytes.Len() {
        dup[i] = bytes[i]
    }
    ord := Trunc[u32](self.atoms.Len())
    prev_head: i32 = if head := self.buckets.Get(&h) { Trunc[i32](*head) } else { -1 }
    try self.atoms.Push(dup[..])
    try self.next.Push(prev_head)
    try self.buckets.Set(h, ord)
    return ord
}

/// Maps writer `atom` via `lookup` into a dense cache ordinal, preserving `ImageNoAtom`.
export AtomTableBuilder.MapAtom[L: AtomLookup](mut self, lookup: &L, atom: u32): OutOfMemory!u32 {
    if atom == lumen.ImageNoAtom {
        return lumen.ImageNoAtom
    }
    if ord := self.id_to_ord.Get(&atom) {
        return *ord
    }
    bytes := lookup.BytesOf(atom) else {
        return lumen.ImageNoAtom
    }
    ord := try self.InternBytes(bytes)
    try self.id_to_ord.Set(atom, ord)
    return ord
}

/// Serializes the atom table: `u32 count`, then per atom `u32 len` + `len` WTF-8 bytes.
export AtomTableBuilder.Encode(&self, a: &Arena): OutOfMemory![]u8 from a {
    var total := 4
    for s in self.atoms.Items() {
        total += 4 + s.Len()
    }
    out := try a.Slice[u8](total)
    _ = bits.WriteU32LE(out, 0, Trunc[u32](self.atoms.Len()))
    var pos := 4
    for s in self.atoms.Items() {
        _ = bits.WriteU32LE(out, pos, Trunc[u32](s.Len()))
        pos += 4
        if s.Len() > 0 {
            (mut out[pos..pos + s.Len()]).CopyFrom(s)
            pos += s.Len()
        }
    }
    return out[..]
}

/// Normalizes all atom IDs and Function/ClassBlueprint function indices in `rec` (on a cloned copy)
/// to cache ordinals before writing its image into a `LUMA` cache entry or app snapshot.
export NormalizeRecord[L: AtomLookup](
    a: &Arena,
    rec: &lumen.CodeRecord,
    lookup: &L,
    atoms: mut AtomTableBuilder,
    ordinals: &Map[u32, u32],
): lumen.LumenError!lumen.CodeRecord from a {
    raw := try lumen.WriteImage(a, rec)
    var copy := try lumen.ReadImage(a, raw)

    // 1. Header `name_atom`.
    copy.name_atom = try atoms.MapAtom(lookup, copy.name_atom)

    // 2. Scope/binding `names` table.
    var nms := copy.names.ItemsMut()
    for i in 0..nms.Len() {
        nms[i].atom = try atoms.MapAtom(lookup, nms[i].atom)
    }

    // 3..9. Constant pool entries & blobs.
    var entries := copy.consts.entries.ItemsMut()
    var blob := copy.consts.blob.ItemsMut()
    for i in 0..entries.Len() {
        e := entries[i]
        boff := int(e.blob_off)
        blen := int(e.blob_len)
        match e.tag {
            .Function {
                ord := ordinals.Get(&e.u32_a) else {
                    fail lumen.BadConstEntry
                }
                entries[i].u32_a = *ord
            }
            .Atom {
                // Always intern directly from the Atom constant's embedded WTF-8 bytes.
                ord := try atoms.InternBytes(blob[boff..boff + blen])
                entries[i].u32_a = ord
            }
            .GlobalDecls | .ScopeDesc {
                cnt := int(e.u32_a)
                if cnt * 5 > blen {
                    fail lumen.BadConstEntry
                }
                for k in 0..cnt {
                    at := boff + k * 5
                    old_a := U32At(blob[..], at)
                    new_a := try atoms.MapAtom(lookup, old_a)
                    _ = bits.WriteU32LE(blob, at, new_a)
                }
            }
            .ClassBlueprint {
                if blen < 13 {
                    fail lumen.BadConstEntry
                }
                old_name := U32At(blob[..], boff)
                if old_name != 0 && old_name != lumen.ImageNoAtom {
                    _ = bits.WriteU32LE(blob, boff, try atoms.MapAtom(lookup, old_name))
                } else {
                    _ = bits.WriteU32LE(blob, boff, lumen.ImageNoAtom)
                }
                priv_cnt := int(U32At(blob[..], boff + 5))
                field_cnt := int(U32At(blob[..], boff + 9))
                if 13 + priv_cnt * 7 + field_cnt * 11 > blen {
                    fail lumen.BadConstEntry
                }
                for k in 0..priv_cnt {
                    at := boff + 13 + k * 7
                    _ = bits.WriteU32LE(blob, at, try atoms.MapAtom(lookup, U32At(blob[..], at)))
                }
                fbase := boff + 13 + priv_cnt * 7
                for k in 0..field_cnt {
                    at := fbase + k * 11
                    fatom := U32At(blob[..], at + 1)
                    if fatom != 0 && fatom != lumen.ImageNoAtom {
                        _ = bits.WriteU32LE(blob, at + 1, try atoms.MapAtom(lookup, fatom))
                    } else {
                        _ = bits.WriteU32LE(blob, at + 1, lumen.ImageNoAtom)
                    }
                    init_fn := U32At(blob[..], at + 7)
                    if init_fn != 0xFFFF_FFFF {
                        ord := ordinals.Get(&init_fn) else {
                            fail lumen.BadConstEntry
                        }
                        _ = bits.WriteU32LE(blob, at + 7, *ord)
                    }
                }
                tbase := fbase + field_cnt * 11
                if tbase + 4 <= boff + blen {
                    pm_cnt := int(U32At(blob[..], tbase))
                    if tbase + 4 + pm_cnt * 9 > boff + blen {
                        fail lumen.BadConstEntry
                    }
                    for k in 0..pm_cnt {
                        at := tbase + 4 + k * 9
                        mfn := U32At(blob[..], at + 5)
                        if mfn != 0xFFFF_FFFF {
                            ord := ordinals.Get(&mfn) else {
                                fail lumen.BadConstEntry
                            }
                            _ = bits.WriteU32LE(blob, at + 5, *ord)
                        }
                    }
                }
            }
            .StructBlueprint {
                if blen < 5 {
                    fail lumen.BadConstEntry
                }
                old_name := U32At(blob[..], boff)
                if old_name != 0 && old_name != lumen.ImageNoAtom {
                    _ = bits.WriteU32LE(blob, boff, try atoms.MapAtom(lookup, old_name))
                } else {
                    _ = bits.WriteU32LE(blob, boff, lumen.ImageNoAtom)
                }
                fcnt := int(e.u32_a)
                if 5 + fcnt * 5 > blen {
                    fail lumen.BadConstEntry
                }
                for k in 0..fcnt {
                    at := boff + 5 + k * 5
                    if (blob[at] & 1) == 0 {
                        fatom := U32At(blob[..], at + 1)
                        if fatom != 0 && fatom != lumen.ImageNoAtom {
                            _ = bits.WriteU32LE(blob, at + 1, try atoms.MapAtom(lookup, fatom))
                        } else {
                            _ = bits.WriteU32LE(blob, at + 1, lumen.ImageNoAtom)
                        }
                    }
                }
            }
            .SwitchTable {
                cnt := int(e.u32_b)
                if cnt * 9 > blen {
                    fail lumen.BadConstEntry
                }
                for k in 0..cnt {
                    at := boff + k * 9
                    if blob[at] != 0 {
                        _ = bits.WriteU32LE(blob, at + 1, try atoms.MapAtom(lookup, U32At(blob[..], at + 1)))
                    }
                }
            }
            .ImportCell {
                old_a := Trunc[u32](Cast[u64](e.i32_val))
                new_a := try atoms.MapAtom(lookup, old_a)
                entries[i].i32_val = Trunc[i32](new_a)
            }
            _ {}
        }
    }
    return copy
}

/// Decodes a `LUMA` atom table section and interns every entry into `interner`, returning the
/// `ordinal -> target_atom_id` slice, or none when the section is malformed or truncated (G1).
export DecodeAtomTable[I: AtomInterner](a: &Arena, sec: []u8, interner: mut I): OutOfMemory!?[]u32 from a {
    count := ValidateAtomTableFraming(sec) else { return none }
    return some(try InternValidatedAtoms(a, sec, count, interner))
}

// Only called on a complete, validated section. A malformed late entry
// must never leave earlier strings pinned in the cluster atom table.
InternValidatedAtoms[I: AtomInterner](a: &Arena, sec: []u8, count: int, interner: mut I): OutOfMemory![]u32 from a {
    remap := try a.Slice[u32](count)
    var pos := 4
    for i in 0..count {
        n := int(U32At(sec, pos))
        pos += 4
        remap[i] = try interner.Intern(sec[pos..pos + n])
        pos += n
    }
    return remap[..]
}

/// Maps a cache atom ordinal `ord` into `remap`, keeping `ImageNoAtom` (returns none if out of bounds).
export RemapOrdinal(ord: u32, remap: []u32): ?u32 {
    if ord == lumen.ImageNoAtom {
        return some(lumen.ImageNoAtom)
    }
    if int(ord) >= remap.Len() {
        return none
    }
    return some(remap[int(ord)])
}

/// Validates all atom ordinals and ClassBlueprint function ordinals in `rec` BEFORE making any
/// functions in the sink (so a hostile entry leaves the code table untouched, G1/SX19).
export CheckRecordOrdinals(rec: &lumen.CodeRecord, atom_count: int, cur_idx: int): bool {
    if rec.name_atom != lumen.ImageNoAtom && int(rec.name_atom) >= atom_count {
        return false
    }
    for nm in rec.names.Items() {
        if nm.atom != lumen.ImageNoAtom && int(nm.atom) >= atom_count {
            return false
        }
    }
    entries := rec.consts.entries.Items()
    blob := rec.consts.blob.Items()
    for e in entries {
        boff := int(e.blob_off)
        blen := int(e.blob_len)
        if boff + blen > blob.Len() {
            return false
        }
        match e.tag {
            .Function {
                if int(e.u32_a) >= cur_idx {
                    return false
                }
            }
            .Atom {
                if e.u32_a != lumen.ImageNoAtom && int(e.u32_a) >= atom_count {
                    return false
                }
            }
            .GlobalDecls | .ScopeDesc {
                cnt := int(e.u32_a)
                if cnt * 5 > blen {
                    return false
                }
                for k in 0..cnt {
                    a := U32At(blob, boff + k * 5)
                    if a != lumen.ImageNoAtom && int(a) >= atom_count {
                        return false
                    }
                }
            }
            .ClassBlueprint {
                if blen < 13 {
                    return false
                }
                na := U32At(blob, boff)
                if na != 0 && na != lumen.ImageNoAtom && int(na) >= atom_count {
                    return false
                }
                pc := int(U32At(blob, boff + 5))
                fc := int(U32At(blob, boff + 9))
                if pc > blen / 7 || fc > blen / 11 || 13 + pc * 7 + fc * 11 > blen {
                    return false
                }
                for k in 0..pc {
                    pa := U32At(blob, boff + 13 + k * 7)
                    if pa != lumen.ImageNoAtom && int(pa) >= atom_count {
                        return false
                    }
                }
                fbase := boff + 13 + pc * 7
                for k in 0..fc {
                    at := fbase + k * 11
                    fa := U32At(blob, at + 1)
                    if fa != 0 && fa != lumen.ImageNoAtom && int(fa) >= atom_count {
                        return false
                    }
                    init_fn := U32At(blob, at + 7)
                    if init_fn != 0xFFFF_FFFF && int(init_fn) >= cur_idx {
                        return false
                    }
                }
                tbase := fbase + fc * 11
                if tbase + 4 <= boff + int(e.blob_len) {
                    pm_cnt := int(U32At(blob, tbase))
                    if pm_cnt > blen / 9 || tbase + 4 + pm_cnt * 9 > boff + blen {
                        return false
                    }
                    for k in 0..pm_cnt {
                        at := tbase + 4 + k * 9
                        mfn := U32At(blob, at + 5)
                        if mfn != 0xFFFF_FFFF && int(mfn) >= cur_idx {
                            return false
                        }
                    }
                }
            }
            .StructBlueprint {
                if blen < 5 {
                    return false
                }
                na := U32At(blob, boff)
                if na != 0 && na != lumen.ImageNoAtom && int(na) >= atom_count {
                    return false
                }
                fc := int(e.u32_a)
                if fc > blen / 5 || 5 + fc * 5 > blen {
                    return false
                }
                for k in 0..fc {
                    at := boff + 5 + k * 5
                    if (blob[at] & 1) == 0 {
                        fa := U32At(blob, at + 1)
                        if fa != 0 && fa != lumen.ImageNoAtom && int(fa) >= atom_count {
                            return false
                        }
                    }
                }
            }
            .SwitchTable {
                cnt := int(e.u32_b)
                if cnt > blen / 9 || cnt * 9 > blen {
                    return false
                }
                for k in 0..cnt {
                    at := boff + k * 9
                    if blob[at] != 0 {
                        sa := U32At(blob, at + 1)
                        if sa != lumen.ImageNoAtom && int(sa) >= atom_count {
                            return false
                        }
                    }
                }
            }
            .ImportCell {
                ia := Trunc[u32](Cast[u64](e.i32_val))
                if ia != lumen.ImageNoAtom && int(ia) >= atom_count {
                    return false
                }
            }
            _ {}
        }
    }
    return true
}

/// Rewrites all validated atom ordinals and Function/ClassBlueprint function ordinals in `rec` to
/// target agent atom IDs `remap` and target code-table function indices `made`.
export ApplyRemap(rec: mut lumen.CodeRecord, remap: []u32, made: []u32) {
    if v := RemapOrdinal(rec.name_atom, remap) {
        rec.name_atom = v
    }
    var nms := rec.names.ItemsMut()
    for i in 0..nms.Len() {
        if v := RemapOrdinal(nms[i].atom, remap) {
            nms[i].atom = v
        }
    }
    var entries := rec.consts.entries.ItemsMut()
    var blob := rec.consts.blob.ItemsMut()
    for i in 0..entries.Len() {
        e := entries[i]
        boff := int(e.blob_off)
        match e.tag {
            .Function {
                entries[i].u32_a = made[int(e.u32_a)]
            }
            .Atom {
                if v := RemapOrdinal(e.u32_a, remap) {
                    entries[i].u32_a = v
                }
            }
            .GlobalDecls | .ScopeDesc {
                for k in 0..int(e.u32_a) {
                    at := boff + k * 5
                    if v := RemapOrdinal(U32At(blob[..], at), remap) {
                        _ = bits.WriteU32LE(blob, at, v)
                    }
                }
            }
            .ClassBlueprint {
                na := U32At(blob[..], boff)
                if na == lumen.ImageNoAtom {
                    _ = bits.WriteU32LE(blob, boff, 0)
                } else if v := RemapOrdinal(na, remap) {
                    _ = bits.WriteU32LE(blob, boff, v)
                }
                pc := int(U32At(blob[..], boff + 5))
                fc := int(U32At(blob[..], boff + 9))
                for k in 0..pc {
                    at := boff + 13 + k * 7
                    if v := RemapOrdinal(U32At(blob[..], at), remap) {
                        _ = bits.WriteU32LE(blob, at, v)
                    }
                }
                fbase := boff + 13 + pc * 7
                for k in 0..fc {
                    at := fbase + k * 11
                    fa := U32At(blob[..], at + 1)
                    if fa == lumen.ImageNoAtom {
                        _ = bits.WriteU32LE(blob, at + 1, 0)
                    } else if v := RemapOrdinal(fa, remap) {
                        _ = bits.WriteU32LE(blob, at + 1, v)
                    }
                    init_fn := U32At(blob[..], at + 7)
                    if init_fn != 0xFFFF_FFFF {
                        _ = bits.WriteU32LE(blob, at + 7, made[int(init_fn)])
                    }
                }
                tbase := fbase + fc * 11
                if tbase + 4 <= boff + int(e.blob_len) {
                    pm_cnt := int(U32At(blob[..], tbase))
                    for k in 0..pm_cnt {
                        at := tbase + 4 + k * 9
                        mfn := U32At(blob[..], at + 5)
                        if mfn != 0xFFFF_FFFF {
                            _ = bits.WriteU32LE(blob, at + 5, made[int(mfn)])
                        }
                    }
                }
            }
            .StructBlueprint {
                na := U32At(blob[..], boff)
                if na == lumen.ImageNoAtom {
                    _ = bits.WriteU32LE(blob, boff, 0)
                } else if v := RemapOrdinal(na, remap) {
                    _ = bits.WriteU32LE(blob, boff, v)
                }
                for k in 0..int(e.u32_a) {
                    at := boff + 5 + k * 5
                    if (blob[at] & 1) == 0 {
                        fa := U32At(blob[..], at + 1)
                        if fa == lumen.ImageNoAtom {
                            _ = bits.WriteU32LE(blob, at + 1, 0)
                        } else if v := RemapOrdinal(fa, remap) {
                            _ = bits.WriteU32LE(blob, at + 1, v)
                        }
                    }
                }
            }
            .SwitchTable {
                for k in 0..int(e.u32_b) {
                    at := boff + k * 9
                    if blob[at] != 0 {
                        if v := RemapOrdinal(U32At(blob[..], at + 1), remap) {
                            _ = bits.WriteU32LE(blob, at + 1, v)
                        }
                    }
                }
            }
            .ImportCell {
                ia := Trunc[u32](Cast[u64](e.i32_val))
                if v := RemapOrdinal(ia, remap) {
                    entries[i].i32_val = Trunc[i32](v)
                }
            }
            _ {}
        }
    }
}

// The index preserves Prism body identities across cache hits without
// embedding the caller's source or parsing the same file a second time.
const IndexEntryBytes: int = 8
const BodyIdOffset: int = 4

struct ImageIndex {
    size: u32
    body_id: u32
}

WriteIndex(bytes: mut []u8, offset: int, index: []ImageIndex) {
    for i in 0..index.Len() {
        at := offset + IndexEntryBytes * i
        _ = bits.WriteU32LE(bytes, at, index[i].size)
        _ = bits.WriteU32LE(bytes, at + BodyIdOffset, index[i].body_id)
    }
}

/// Builds a portable `"LUMA"` cache entry with full atom-table normalization while delegating live
/// function creation to `inner`. Use `LoadScript` to load and remap into any target session.
export view struct LumaWriter[S: lumen.RecordSink] {
    /// The underlying sink (accessible after `Seal`).
    export inner: S
    lookup: MapAtomLookup
    a: &Arena
    out: List[u8]
    index: List[ImageIndex]
    ordinals: Map[u32, u32]
    atoms: AtomTableBuilder
}

/// Creates a portable atom-normalizing cache entry writer over `inner` and `lookup`.
export LumaWriter[S].New(a: &Arena, inner: S, lookup: MapAtomLookup): OutOfMemory!LumaWriter[S] from a, inner, lookup {
    var out := List[u8].New(a)
    try out.Resize(AtomHeaderBytes, 0)
    return LumaWriter[S](
        inner: inner,
        lookup: lookup,
        a: a,
        out: out,
        index: List[ImageIndex].New(a),
        ordinals: Map[u32, u32].New(a),
        atoms: AtomTableBuilder.New(a),
    )
}

impl[S: lumen.RecordSink] lumen.RecordSink for LumaWriter[S] {
    Make(mut self, rec: &lumen.CodeRecord, body_id: u32): lumen.LumenError!u32 {
        fn_index := try self.inner.Make(rec, body_id)
        norm := try NormalizeRecord(self.a, rec, &self.lookup, mut self.atoms, &self.ordinals)
        img := try lumen.WriteImage(self.a, &norm)
        try self.out.Extend(img)
        try self.ordinals.Set(fn_index, Trunc[u32](self.index.Len()))
        try self.index.Push(ImageIndex(size: Trunc[u32](img.Len()), body_id: body_id))
        return fn_index
    }
}

/// Seals the portable `"LUMA"` entry (header + normalized images + image index + atom table + BLAKE3 trailer).
export LumaWriter[S].Seal(self, root: u32, key: &Key, build: &BuildId): (entry: ?[]u8, inner: S) from self {
    LumaWriter(inner, lookup: _, a, out, index, ordinals, atoms) := self
    root_ordinal := ordinals.Get(&root) else {
        return (entry: none, inner)
    }
    atom_sec := atoms.Encode(a) else {
        return (entry: none, inner)
    }
    var entry := out
    index_at := entry.Len()
    atoms_at := index_at + IndexEntryBytes * index.Len()
    body := atoms_at + atom_sec.Len()
    entry.Resize(body + TrailerBytes, 0) else {
        return (entry: none, inner)
    }
    bytes := entry.ItemsMut()
    WriteIndex(bytes, index_at, index.Items())
    if atom_sec.Len() > 0 {
        (mut bytes[atoms_at..body]).CopyFrom(atom_sec)
    }
    _ = bits.WriteU32LE(bytes, OffMagic, LumaMagic)
    _ = bits.WriteU32LE(bytes, OffVersion, lumen.LumenFormatVersion)
    (mut bytes[OffBuild..OffBuild + 32]).CopyFrom(build)
    (mut bytes[OffKey..OffKey + 32]).CopyFrom(key)
    _ = bits.WriteU32LE(bytes, OffCount, Trunc[u32](index.Len()))
    _ = bits.WriteU32LE(bytes, OffRoot, *root_ordinal)
    _ = bits.WriteU32LE(bytes, OffAtomSecLen, Trunc[u32](atom_sec.Len()))
    trailer := hash.Blake3(bytes[0..body])
    (mut bytes[body..]).CopyFrom(&trailer)
    return (entry: some(entry.Done()[..]), inner)
}
