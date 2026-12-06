// Why: a corrupted or stale bytecode cache entry must fail cleanly as a cache miss without leaving
// partial functions in the code table.
//
// What: Load and LoadWithAtoms.
//
// How: validates the entry header, key, build ID, trailer hash, and every function image layout before
// invoking the RecordSink to allocate functions in child-first order.

import lumen
import std.hash
import std.simd

// A checked entry's shape: its function count, its root's ordinal, and where its length table starts.
struct Shape {
    count: int
    root: int
    lens_at: int
}

/// Makes through `sink` the functions of `entry`, the bytes the host's hook gave for `key`, children first as the
/// generator made them, and returns the root's function index. None, a miss to compile from source, when `entry`
/// is not a whole, undamaged entry of `key` and build `build`: its magic, format version, build id, key or
/// trailer differ, its tables do not add up, an image does not decode, or a Function constant names no function
/// made before it. Each function starts unverified, so it runs only after VerifyAndPublish passes over its image
/// Hashes `entry` once; O(entry length) besides the sink's work. Errors are the sink's or OutOfMemory.
export Load[S: lumen.RecordSink](a: &Arena, entry: []u8, key: &Key, build: &BuildId, sink: mut S): lumen.LumenError!?u32 {
    shape := CheckEntry(entry, key, build) else {
        return none
    }
    var recs := try DecodeImages(a, entry, &shape) else {
        return none
    }
    // Every record decoded and every Function constant names an earlier one: make them, renaming ordinals to the
    // function indexes `sink` gives.
    var made := try a.Slice[u32](shape.count)
    for i in 0..shape.count {
        var entries := recs.ItemsMut()[i].consts.entries.ItemsMut()
        for j in 0..entries.Len() {
            if entries[j].tag == lumen.ConstTag.Function {
                entries[j].u32_a = made[int(entries[j].u32_a)]
            }
        }
        made[i] = try sink.Make(&recs.Items()[i])
    }
    return some(made[shape.root])
}

// The shape of `entry` if its header names `key` and `build`, its trailer is the hash of the rest, and its length
// table covers exactly the bytes between the header and the table.
CheckEntry(entry: []u8, key: &Key, build: &BuildId): ?Shape {
    if entry.Len() < HeaderBytes + TrailerBytes {
        return none
    }
    if U32At(entry, OffMagic) != Magic || U32At(entry, OffVersion) != lumen.LumenFormatVersion {
        return none
    }
    if !simd.Equal(entry[OffBuild..OffBuild + 32], build[..]) || !simd.Equal(entry[OffKey..OffKey + 32], key[..]) {
        return none
    }
    body := entry.Len() - TrailerBytes
    sum := hash.Blake3(entry[0..body])
    if !simd.Equal(sum[..], entry[body..]) {
        return none
    }
    count := int(U32At(entry, OffCount))
    root := int(U32At(entry, OffRoot))
    if root >= count || count > (body - HeaderBytes) / 4 {
        return none
    }
    lens_at := body - 4 * count
    images := lens_at - HeaderBytes
    // Stops as soon as the lengths pass the image bytes, so the sum stays below images + 2^32 and cannot
    // overflow, however many lengths a malformed entry holds.
    var total := 0
    for i in 0..count {
        total += int(U32At(entry, lens_at + 4 * i))
        if total > images {
            return none
        }
    }
    if total != images {
        return none
    }
    return some(Shape(count: count, root: root, lens_at: lens_at))
}

// Decodes every image of a checked entry into a record: none if one does not decode or names, in a Function
// constant, an ordinal not before its own (the generator makes children first).
DecodeImages(a: &Arena, entry: []u8, shape: &Shape): OutOfMemory!?List[lumen.CodeRecord] from a {
    var recs := List[lumen.CodeRecord].New(a)
    var at := HeaderBytes
    for i in 0..shape.count {
        n := int(U32At(entry, shape.lens_at + 4 * i))
        rec := lumen.ReadImage(a, entry[at..at + n]) else err {
            match err {
                OutOfMemory { fail OutOfMemory }
                _ { return none }
            }
        }
        for e in rec.consts.entries.Items() {
            if e.tag == lumen.ConstTag.Function && int(e.u32_a) >= i {
                return none
            }
        }
        try recs.Push(rec)
        at += n
    }
    return some(recs)
}

// Checked shape of a portable `"LUMA"` entry carrying an Atom Table section.
struct AtomShape {
    count: int
    root: int
    lens_at: int
    atoms_at: int
    atoms_len: int
}

/// Loads a portable `"LUMA"` cache entry into `sink`, re-interning every cached atom string through
/// `interner` so the loaded records use the target session/cluster's exact atom IDs (never stale
/// IDs across sessions). Returns none (cache miss) on any header, key, build, trailer, atom table,
/// or ordinal mismatch without creating any function in `sink` and without panicking.
export LoadWithAtoms[S: lumen.RecordSink, I: AtomInterner](
    a: &Arena,
    entry: []u8,
    key: &Key,
    build: &BuildId,
    sink: mut S,
    interner: mut I,
): lumen.LumenError!?u32 {
    shape := CheckAtomEntry(entry, key, build) else {
        return none
    }
    remap := try DecodeAtomTable(a, entry[shape.atoms_at..shape.atoms_at + shape.atoms_len], interner) else {
        return none
    }
    var recs := List[lumen.CodeRecord].New(a)
    var at := AtomHeaderBytes
    for i in 0..shape.count {
        n := int(U32At(entry, shape.lens_at + 4 * i))
        rec := lumen.ReadImage(a, entry[at..at + n]) else err {
            match err {
                OutOfMemory { fail OutOfMemory }
                _ { return none }
            }
        }
        if !CheckRecordOrdinals(&rec, remap.Len(), i) {
            return none
        }
        try recs.Push(rec)
        at += n
    }
    var made := try a.Slice[u32](shape.count)
    for i in 0..shape.count {
        ApplyRemap(mut recs.ItemsMut()[i], remap, made[..])
        made[i] = try sink.Make(&recs.Items()[i])
    }
    return some(made[shape.root])
}

// Validates header, BLAKE3 trailer, image length table, and atom section bounds of a `"LUMA"` entry.
CheckAtomEntry(entry: []u8, key: &Key, build: &BuildId): ?AtomShape {
    if entry.Len() < AtomHeaderBytes + TrailerBytes {
        return none
    }
    if U32At(entry, OffMagic) != MagicAtoms || U32At(entry, OffVersion) != lumen.LumenFormatVersion {
        return none
    }
    if !simd.Equal(entry[OffBuild..OffBuild + 32], build[..]) || !simd.Equal(entry[OffKey..OffKey + 32], key[..]) {
        return none
    }
    body := entry.Len() - TrailerBytes
    sum := hash.Blake3(entry[0..body])
    if !simd.Equal(sum[..], entry[body..]) {
        return none
    }
    count := int(U32At(entry, OffCount))
    root := int(U32At(entry, OffRoot))
    atoms_len := int(U32At(entry, OffAtomSecLen))
    if root >= count || atoms_len < 4 || atoms_len > body - AtomHeaderBytes {
        return none
    }
    atoms_at := body - atoms_len
    if count > (atoms_at - AtomHeaderBytes) / 4 {
        return none
    }
    lens_at := atoms_at - 4 * count
    images := lens_at - AtomHeaderBytes
    var total := 0
    for i in 0..count {
        total += int(U32At(entry, lens_at + 4 * i))
        if total > images {
            return none
        }
    }
    if total != images {
        return none
    }
    return some(AtomShape(count: count, root: root, lens_at: lens_at, atoms_at: atoms_at, atoms_len: atoms_len))
}
