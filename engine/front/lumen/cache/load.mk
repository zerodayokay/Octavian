// Why: A corrupt entry must not create functions or intern its strings.
// What: The LUMA script and module loaders, with optional source-key checks.
// How: Validate the entire envelope and all image ordinals before touching
// the target atom table. Create unverified functions in child-first order.

import lumen

/// Loads a script and returns its unverified root, or none on a cache miss.
export LoadScript[S: lumen.RecordSink, I: AtomInterner](
    a: &Arena, entry: []u8, expected_key: ?&Key, build: &BuildId, sink: mut S, interner: mut I,
): lumen.LumenError!?u32 {
    reader := OpenLuma(entry, build, expected_key) else { return none }
    if reader.IsModule() {
        return none
    }
    loaded := try reader.Decode(a, sink, interner) else { return none }
    return some(loaded.root)
}

/// Loads a module with remapped metadata and functions, or none on a cache miss.
export LoadModule[S: lumen.RecordSink, I: AtomInterner](
    a: &Arena, entry: []u8, expected_key: ?&Key, build: &BuildId, sink: mut S, interner: mut I,
): lumen.LumenError!?lumen.CompiledModule from a {
    reader := OpenLuma(entry, build, expected_key) else { return none }
    if !reader.IsModule() {
        return none
    }
    loaded := try reader.Decode(a, sink, interner) else { return none }
    (root: _, compiled) := loaded
    return compiled
}

/// A validated layout bound to the bytes whose checksum and build ID
/// were checked. The same view selects the evaluator and decodes the entry.
export view struct LumaReader {
    entry: []u8
    layout: LumaLayout
}

/// Validate the immutable envelope once. Each decoded function still needs LV verification.
export OpenLuma(entry: []u8, build: &BuildId, expected_key: ?&Key): LumaError!LumaReader from entry {
    lay := try CheckLumaLayout(entry, some(build), expected_key)
    return LumaReader(entry: entry, layout: lay)
}

/// True when this envelope carries module metadata.
export LumaReader.IsModule(&self): bool {
    return self.layout.is_module
}

/// Remap a validated envelope into the target atom table and unverified record sink.
export LumaReader.Decode[S: lumen.RecordSink, I: AtomInterner](
    &self, a: &Arena, sink: mut S, interner: mut I,
): lumen.LumenError!?(root: u32, compiled: ?lumen.CompiledModule) from a {
    entry := self.entry
    lay := self.layout
    // The image index has already been checked against the minimum
    // image size. Allocate once for precisely the validated count.
    var recs := try List[lumen.CodeRecord].WithCapacity(a, lay.count)
    var at := lay.hdr_bytes
    for i in 0..lay.count {
        n := int(U32At(entry, lay.index_at + IndexEntryBytes * i))
        rec := lumen.ReadImage(a, entry[at..at + n]) else err {
            match err {
                OutOfMemory { fail OutOfMemory }
                _ { return none }
            }
        }
        if !CheckRecordOrdinals(&rec, lay.atom_count, i) {
            return none
        }
        try recs.Push(rec)
        at += n
    }

    atoms := entry[lay.atoms_at..lay.atoms_at + lay.atoms_len]
    remap := try InternValidatedAtoms(a, atoms, lay.atom_count, interner)
    var module_opt: ?lumen.CompiledModule = none
    if lay.is_module {
        meta := entry[lay.mod_at..lay.mod_at + lay.mod_len]
        compiled := try DecodeModuleMeta(a, meta, remap, 0) else { return none }
        module_opt = some(compiled)
    }
    made := try a.Slice[u32](lay.count)
    for i in 0..lay.count {
        ApplyRemap(mut recs.ItemsMut()[i], remap, made[..])
        id := U32At(entry, lay.index_at + IndexEntryBytes * i + BodyIdOffset)
        made[i] = try sink.Make(&recs.Items()[i], id)
    }
    root := made[lay.root]
    if cm := module_opt {
        var result := cm
        result.root_fn = root
        return some((root: root, compiled: some(result)))
    }
    return some((root: root, compiled: none))
}
