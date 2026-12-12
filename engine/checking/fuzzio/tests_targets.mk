// Why: promoted fuzz targets and REPRL transports must execute cleanly without panicking on corpus or corrupt inputs.
// What: testing.Fuzz entries for heap_image through ray_bytecode plus REPRL session, StreamReprlTransport, and snapshot corruption tests.
// How: wraps each target in testing.Fuzz and tests handshake, SHM publishing, and truncated/mutated OCTI snapshots.

import oct_heap.image
import std.testing
import std.text

test "heap_image" {
    testing.Fuzz(FuzzHeapImage)
}

test "prism_lex" {
    testing.Fuzz(FuzzPrismLex)
}

test "lumen_decode" {
    testing.Fuzz(FuzzLumenDecode)
}

test "temporal" {
    testing.Fuzz(FuzzTemporalParse)
}

test "unicode_case" {
    testing.Fuzz(FuzzUnicodeCase)
}

test "reprl_wire" {
    testing.Fuzz(FuzzReprlWire)
}

test "uri_base64" {
    testing.Fuzz(FuzzUriBase64Hex)
}

test "ts_tokens" {
    testing.Fuzz(FuzzTsTokens)
}

test "ray_bytecode" {
    testing.Fuzz(FuzzRayBytecode)
}

test "REPRL session handshake, script execution, SHM coverage, fuzzout, and A-08 reset policy" (sys: &System) {
    a := sys.arena
    s1 := b"var a = 1 + 2;"
    s2 := b"\x80tainted_script();"
    var ctrl_in := List[u8].New(a)
    for b in EncodeHelo() { ctrl_in.Push(b).Must() }
    for b in EncodeExecCommand(Trunc[u64](s1.Len())) { ctrl_in.Push(b).Must() }
    for b in EncodeExecCommand(Trunc[u64](s2.Len())) { ctrl_in.Push(b).Must() }

    var data_in := List[u8].New(a)
    for b in s1 { data_in.Push(b).Must() }
    for b in s2 { data_in.Push(b).Must() }

    var sess := ReprlSession.New(a, 10, 16, 256, 256, 1024).Must()
    var tr := MemoryReprlTransport.New(a, ctrl_in.Items(), data_in.Items())
    var exec := DummyReprlExec(resets: 0)
    var sbuf := a.Slice[u8](1024).Must()
    Assert(sess.RunLoop(a, mut tr, mut exec, sbuf))
    Assert(sess.phase == ReprlPhase.Closed)
    Assert(sess.policy.total_execs == 2)
    // Script 2 had high bit set -> marked cluster tainted -> forced 1 cluster reset!
    Assert(sess.policy.cluster_resets == 1 && exec.resets == 1)
    Assert(tr.shm_publishes == 2)
    Assert(sess.seen_cov.EdgeCount() == 2)
    // ctrl_out has HELO (4 bytes) + status1 (4 bytes) + status2 (4 bytes) = 12 bytes.
    Assert(tr.ctrl_out.Len() == 12)
    Assert(VerifyHelo(tr.ctrl_out.Items()[0..4]))
    Assert(DecodeStatus(tr.ctrl_out.Items()[4..8]).Must() == ReprlStatusOk)
    Assert(DecodeStatus(tr.ctrl_out.Items()[8..12]).Must() == ReprlStatusOk)
    sum := FormatReprlSummary(a, &sess).Must()
    Assert(sum.Len() > 10)
}

test "REPRL StreamReprlTransport roundtrip works cross-platform" (sys: &System) {
    a := sys.arena
    s1 := b"1 + 2"
    var wire := List[u8].New(a)
    for b in EncodeHelo() { wire.Push(b).Must() }
    for b in EncodeExecCommand(Trunc[u64](s1.Len())) { wire.Push(b).Must() }
    for b in s1 { wire.Push(b).Must() }

    var r := Reader.Of(wire.Items())
    var sink: [64]u8 = [0; 64]
    var out := text.Capped.New(mut sink)
    var w := out.Writer()
    var tr := StreamReprlTransport.New(r, w)
    var sess := ReprlSession.New(a, 4, 8, 256, 256, 512).Must()
    var exec := DummyReprlExec(resets: 0)
    var sbuf := a.Slice[u8](512).Must()
    Assert(sess.RunLoop(a, mut tr, mut exec, sbuf))
    Assert(out.Bytes().Len() == 8)
    Assert(VerifyHelo(out.Bytes()[0..4]))
    Assert(DecodeStatus(out.Bytes()[4..8]).Must() == ReprlStatusOk)
}

test "FuzzHeapImage handles valid encoded OCTI snapshot and corrupted variants without panicking" (sys: &System) {
    a := sys.arena
    empty_blob: [0]u8 = []
    empty_atoms: [0]image.AtomEntry = []
    empty_syms: [0]image.SymbolEntry = []
    empty_shapes: [0]image.ShapeEntry = []
    empty_cells: [0]image.CellEntry = []
    empty_relocs: [0]image.FieldReloc = []
    empty_intr: [0]image.EncodedValue = []
    empty_glob: [0]image.GlobalEntry = []
    snap := image.SnapshotData(
        abi_fingerprint: image.BaseAbiFingerprint(),
        global_proto_kind: image.ShapeProtoKind.Raw,
        global_proto_raw: 0,
        global_proto_ref: image.NullNodeRef,
        global_extensible: true,
        blob: &empty_blob,
        atoms: &empty_atoms,
        symbols: &empty_syms,
        shapes: &empty_shapes,
        cells: &empty_cells,
        relocs: &empty_relocs,
        intrinsics: &empty_intr,
        globals: &empty_glob,
        code_bundle: &empty_blob,
    )
    enc := image.EncodeSnapshot(a, &snap).Must()
    FuzzHeapImage(enc)
    // Truncated and bit-flipped variants must never panic (G1).
    for cut in [0, 1, 4, 16, 63, 64] {
        if cut <= enc.Len() {
            FuzzHeapImage(enc[0..cut])
        }
    }
    var mutated := a.Slice[u8](enc.Len()).Must()
    mutated.CopyFrom(enc)
    mutated[0] = mutated[0] ^ 0xFF
    FuzzHeapImage(mutated[..])
}
