// Why: verifies `OCTI` snapshot round-trip determinism, corrupt-input rejection without panics, and adversarial type/kind validation.
// What: tests for `EncodeSnapshot`, `VerifySnapshot`, and `DecodeSnapshot` across valid, truncated, and forged inputs.
// How: builds synthetic snapshots with atoms, symbols, shapes, cells, relocations, intrinsics, and globals, then mutates bytes and tags to verify error paths.

import oct_base.bits
import std.hash
import std.simd
import word

SampleSnapshot(a: &Arena): OutOfMemory!SnapshotData from a {
    // Blob layout: "Object" [0..6], "length" [6..12], cell0 payload [12..36].
    blob := try a.Slice[u8](36)
    s0 := b"Object"
    s1 := b"length"
    for i in 0..6 {
        blob[i] = s0[i]
        blob[6 + i] = s1[i]
    }
    for i in 12..36 {
        blob[i] = 0
    }
    _ = bits.WriteU64LE(blob, 28, word.BoxInt32(42))

    atoms := try a.Slice[AtomEntry](2)
    atoms[0] = AtomEntry(off: 0, len: 6)
    atoms[1] = AtomEntry(off: 6, len: 6)

    symbols := try a.Slice[SymbolEntry](1)
    symbols[0] = SymbolEntry(
        kind: SymbolKind.WellKnown,
        wk_id: 3,
        flags: 2,
        desc: EncodedValue(kind: ValKind.String, raw: 0, target: NodeRef(kind: RefKind.Atom, id: 0)),
    )

    shapes := try a.Slice[ShapeEntry](2)
    shapes[0] = ShapeEntry(
        parent: NoParentShape,
        instance_type: 1,
        flags: 1,
        inline_cap: 2,
        internal_words: 0,
        transition_kind: 0,
        transition_attrs: 0,
        proto_kind: ShapeProtoKind.Raw,
        key_kind: ShapeKeyKind.Raw,
        is_agent_local: false,
        proto_raw: word.Null,
        proto_ref: NullNodeRef,
        key_raw: 0,
        key_ref: NullNodeRef,
    )
    shapes[1] = ShapeEntry(
        parent: 0,
        instance_type: 1,
        flags: 1,
        inline_cap: 2,
        internal_words: 0,
        transition_kind: 1,
        transition_attrs: 7,
        proto_kind: ShapeProtoKind.Raw,
        key_kind: ShapeKeyKind.NodeRef,
        is_agent_local: false,
        proto_raw: word.Null,
        proto_ref: NullNodeRef,
        key_raw: 0,
        key_ref: NodeRef(kind: RefKind.Atom, id: 1),
    )

    cells := try a.Slice[CellEntry](1)
    cells[0] = CellEntry(
        is_dynamic_shape: true,
        is_string_bytes: false,
        shape_id: 1,
        aux8: 0,
        aux16: 0,
        cell_bytes: 32,
        payload_off: 12,
        payload_len: 24,
    )

    relocs := try a.Slice[FieldReloc](1)
    relocs[0] = FieldReloc(
        cell_id: 0,
        off: 16,
        kind: RelocKind.Value,
        val_kind: ValKind.String,
        target: NodeRef(kind: RefKind.Atom, id: 0),
    )

    intrinsics := try a.Slice[EncodedValue](2)
    intrinsics[0] = EncodedValue(kind: ValKind.Object, raw: 0, target: NodeRef(kind: RefKind.Cell, id: 0))
    intrinsics[1] = RawEncodedValue(word.Undefined)

    globals := try a.Slice[GlobalEntry](1)
    globals[0] = GlobalEntry(
        key: NodeRef(kind: RefKind.Atom, id: 0),
        attrs: 5,
        val: EncodedValue(kind: ValKind.Object, raw: 0, target: NodeRef(kind: RefKind.Cell, id: 0)),
    )

    return SnapshotData(
        abi_fingerprint: MixFingerprint(BaseAbiFingerprint(), 0x1234_5678),
        global_proto_kind: ShapeProtoKind.Raw,
        global_proto_raw: word.Null,
        global_proto_ref: NullNodeRef,
        global_extensible: true,
        blob: blob[..],
        atoms: atoms[..],
        symbols: symbols[..],
        shapes: shapes[..],
        cells: cells[..],
        relocs: relocs[..],
        intrinsics: intrinsics[..],
        globals: globals[..],
        code_bundle: blob[0..0],
    )
}

test "OCTI binary snapshot round-trip and determinism" (sys: &System) {
    a := sys.arena
    snap := try SampleSnapshot(a)
    bytes1 := try EncodeSnapshot(a, &snap)
    bytes2 := try EncodeSnapshot(a, &snap)
    Assert(simd.Equal(bytes1, bytes2))
    Assert(bytes1.Len() > SnapshotHeaderBytes)
    Assert(bytes1[0] == 0x4F && bytes1[1] == 0x43 && bytes1[2] == 0x54 && bytes1[3] == 0x49)

    info := try VerifySnapshot(bytes1, some(snap.abi_fingerprint))
    Assert(info.version == SnapshotVersion)
    Assert(info.atom_count == 2 && info.symbol_count == 1 && info.shape_count == 2 && info.cell_count == 1)
    Assert(info.reloc_count == 1 && info.intrinsic_count == 2 && info.global_count == 1)

    dec := try DecodeSnapshot(a, bytes1, some(snap.abi_fingerprint))
    Assert(dec.abi_fingerprint == snap.abi_fingerprint)
    Assert(dec.atoms.Len() == 2 && simd.Equal(dec.AtomBytes(0), b"Object"))
    Assert(simd.Equal(dec.AtomBytes(1), b"length"))
    Assert(dec.shapes.Len() == 2 && dec.shapes[1].parent == 0)
    Assert(dec.cells.Len() == 1 && dec.cells[0].cell_bytes == 32 && dec.CellPayload(0).Len() == 24)
    Assert(dec.relocs.Len() == 1 && dec.relocs[0].off == 16 && dec.relocs[0].target.kind == RefKind.Atom)
    Assert(dec.globals.Len() == 1 && dec.globals[0].attrs == 5)
}

test "OCTI snapshot G1 panic-free validation rejects corrupt, truncated, and mismatched inputs" (sys: &System) {
    a := sys.arena
    snap := try SampleSnapshot(a)
    good := try EncodeSnapshot(a, &snap)

    // 1. Every truncation prefix must fail cleanly without panic.
    for cut in 0..good.Len() {
        var got_err := false
        _ = VerifySnapshot(good[0..cut], some(snap.abi_fingerprint)) else err {
            match err {
                Truncated { got_err = true }
                _ { Assert(false) }
            }
        }
        Assert(got_err)
    }

    // 2. Trailing byte must fail with TrailingBytes.
    extra := try a.Slice[u8](good.Len() + 1)
    for i in 0..good.Len() {
        extra[i] = good[i]
    }
    extra[good.Len()] = 0xAA
    var trailing_err := false
    _ = VerifySnapshot(extra[..], some(snap.abi_fingerprint)) else err {
        match err {
            TrailingBytes { trailing_err = true }
            _ { Assert(false) }
        }
    }
    Assert(trailing_err)

    // 3. Wrong expected fingerprint must fail with FingerprintMismatch.
    var fp_err := false
    _ = VerifySnapshot(good, some(snap.abi_fingerprint ^ 1)) else err {
        match err {
            FingerprintMismatch { fp_err = true }
            _ { Assert(false) }
        }
    }
    Assert(fp_err)

    // 4. Single-bit flip at every byte position must fail cleanly (magic/version/flags/checksum/etc.).
    mut_buf := try a.Slice[u8](good.Len())
    for i in 0..good.Len() {
        for j in 0..good.Len() {
            mut_buf[j] = good[j]
        }
        mut_buf[i] = mut_buf[i] ^ 0x01
        var failed := false
        _ = DecodeSnapshot(a, mut_buf[..], some(snap.abi_fingerprint)) else {
            failed = true
        }
        Assert(failed)
    }
}

ReSignOcti(buf: mut []u8) {
    var st := hash.Blake3State.New()
    st.Bytes(buf[0..32])
    st.Bytes(buf[SnapshotHeaderBytes..])
    sum := st.Sum()
    for i in 0..32 {
        buf[32 + i] = sum[i]
    }
}

test "OCTI snapshot [B-12] adversarial security: rejects forged Raw refs/sentinels, ValKind/RefKind confusion, invalid proto/global keys, and Raw Value relocs" (sys: &System) {
    a := sys.arena
    snap := try SampleSnapshot(a)
    good := try EncodeSnapshot(a, &snap)

    // 1. Forged ValKind.Raw holding a heap Object reference (`0xFFFB_0000_0000_0001`) or `word.Exc` sentinel
    //    inside intrinsic[1] (which is `RawEncodedValue(word.Undefined)` in SampleSnapshot) with VALID BLAKE3.
    var raw_off := -1
    for i in SnapshotHeaderBytes..(good.Len() - 9) {
        if good[i] == u8(ValKind.Raw) {
            if w := bits.ReadU64LE(good, i + 1) {
                if w == word.Undefined {
                    raw_off = i + 1
                    break
                }
            }
        }
    }
    Assert(raw_off > SnapshotHeaderBytes)
    bad_raws: [4]u64 = [word.EncodeObjectUnchecked(1), word.Exc, word.Term, bits.TagWord(word.TagReserved, 1)]
    for bad_raw in bad_raws {
        forged := try a.Slice[u8](good.Len())
        for i in 0..good.Len() { forged[i] = good[i] }
        _ = bits.WriteU64LE(forged, raw_off, bad_raw)
        ReSignOcti(forged)
        var v_fail := false
        _ = VerifySnapshot(forged[..], some(snap.abi_fingerprint)) else { v_fail = true }
        var d_fail := false
        _ = DecodeSnapshot(a, forged[..], some(snap.abi_fingerprint)) else { d_fail = true }
        Assert(v_fail && d_fail)
    }

    // 2. Type-confused `ValKind.Object` pointing to `RefKind.Atom` (in intrinsic[0], right before raw_off - 1).
    intr0_off := raw_off - 1 - 6 // 1B ValKind + 1B RefKind + 4B id
    Assert(good[intr0_off] == u8(ValKind.Object) && good[intr0_off + 1] == u8(RefKind.Cell))
    forged_ref := try a.Slice[u8](good.Len())
    for i in 0..good.Len() { forged_ref[i] = good[i] }
    forged_ref[intr0_off + 1] = u8(RefKind.Atom)
    ReSignOcti(forged_ref)
    var vr_fail := false
    _ = VerifySnapshot(forged_ref[..], some(snap.abi_fingerprint)) else { vr_fail = true }
    var dr_fail := false
    _ = DecodeSnapshot(a, forged_ref[..], some(snap.abi_fingerprint)) else { dr_fail = true }
    Assert(vr_fail && dr_fail)

    // 3. `GlobalEntry.key` with `RefKind.Cell` instead of `Atom|Symbol` (at end of snapshot before val).
    g_key_off := good.Len() - 12 // 5B key NodeRef + 1B attrs + 6B EncodedValue(Object, Cell 0)
    Assert(good[g_key_off] == u8(RefKind.Atom) && good[g_key_off + 5] == 5)
    forged_gk := try a.Slice[u8](good.Len())
    for i in 0..good.Len() { forged_gk[i] = good[i] }
    forged_gk[g_key_off] = u8(RefKind.Cell)
    ReSignOcti(forged_gk)
    var gk_fail := false
    _ = DecodeSnapshot(a, forged_gk[..], some(snap.abi_fingerprint)) else { gk_fail = true }
    Assert(gk_fail)

    // 4. `RelocKind.Value` with `ValKind.Raw` (15B reloc immediately precedes intrinsics).
    reloc_off := intr0_off - 15
    Assert(good[reloc_off + 8] == u8(RelocKind.Value) && good[reloc_off + 9] == u8(ValKind.String))
    forged_rl := try a.Slice[u8](good.Len())
    for i in 0..good.Len() { forged_rl[i] = good[i] }
    forged_rl[reloc_off + 9] = u8(ValKind.Raw)
    ReSignOcti(forged_rl)
    var rl_fail := false
    _ = DecodeSnapshot(a, forged_rl[..], some(snap.abi_fingerprint)) else { rl_fail = true }
    Assert(rl_fail)

    // 5. `ValKind.Object` pointing to an `is_string_bytes == true` cell -> rejected by EncodeSnapshot & DecodeSnapshot!
    var str_snap := try SampleSnapshot(a)
    cells2 := try a.Slice[CellEntry](2)
    cells2[0] = str_snap.cells[0]
    cells2[1] = CellEntry(
        is_dynamic_shape: false,
        is_string_bytes: true,
        shape_id: 2,
        aux8: 0,
        aux16: 0,
        cell_bytes: 0,
        payload_off: 0,
        payload_len: 6,
    )
    str_snap.cells = cells2[..]
    intrs2 := try a.Slice[EncodedValue](2)
    intrs2[0] = EncodedValue(kind: ValKind.String, raw: 0, target: NodeRef(kind: RefKind.Cell, id: 1))
    intrs2[1] = RawEncodedValue(word.Undefined)
    str_snap.intrinsics = intrs2[..]
    good_str := try EncodeSnapshot(a, &str_snap)
    // Mutate `ValKind.String` -> `ValKind.Object` on cell 1 (which has `is_string_bytes == true`) + re-sign BLAKE3!
    var s_off := -1
    for i in SnapshotHeaderBytes..(good_str.Len() - 6) {
        if good_str[i] == u8(ValKind.String) && good_str[i + 1] == u8(RefKind.Cell) {
            if cid := bits.ReadU32LE(good_str, i + 2) {
                if cid == 1 {
                    s_off = i
                    break
                }
            }
        }
    }
    Assert(s_off > SnapshotHeaderBytes)
    forged_sc := try a.Slice[u8](good_str.Len())
    for i in 0..good_str.Len() { forged_sc[i] = good_str[i] }
    forged_sc[s_off] = u8(ValKind.Object)
    ReSignOcti(forged_sc)
    var sc_fail := false
    _ = DecodeSnapshot(a, forged_sc[..], some(str_snap.abi_fingerprint)) else { sc_fail = true }
    Assert(sc_fail)
}
