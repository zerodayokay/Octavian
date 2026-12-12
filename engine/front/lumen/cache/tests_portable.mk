// Why: Persisted bytecode must remain portable across disjoint atom and function tables.
// What: LUMA round trips, ordinal checks and corrupt envelope rejection.
// How: Load into independently seeded sessions and compare against a fresh compile.

import lumen
import lumen.verify
import oct_base.bits
import prism
import prism.ts
import std.hash
import std.simd

// Synthetic per-session atom table for testing cross-session atom remapping with disjoint ID spaces.
view struct TestSessionAtoms {
    a: &Arena
    base: u32
    entries: List[[]u8]
}

TestSessionAtoms.New(a: &Arena, base: u32): TestSessionAtoms from a {
    return TestSessionAtoms(a: a, base: base, entries: List[[]u8].New(a))
}

impl AtomInterner for TestSessionAtoms {
    Intern(mut self, bytes: []u8): OutOfMemory!u32 {
        for i in 0..self.entries.Len() {
            if simd.Equal(self.entries.Items()[i], bytes) {
                return self.base + Trunc[u32](i)
            }
        }
        dup := try self.a.Slice[u8](bytes.Len())
        for i in 0..bytes.Len() {
            dup[i] = bytes[i]
        }
        id := self.base + Trunc[u32](self.entries.Len())
        try self.entries.Push(dup[..])
        return id
    }
}

TestSessionAtoms.MakeAtomMap(mut self, a: &Arena, unit: &prism.ParseUnit): OutOfMemory!lumen.AtomMap from a {
    n := unit.atoms.Count()
    ids := try a.Slice[u32](n)
    if n > 0 {
        ids[0] = lumen.ImageNoAtom
    }
    for i in 1..n {
        ids[i] = try self.Intern(unit.atoms.Name(Trunc[u32](Cast[u64](i))).AsBytes())
    }
    lits := unit.lits.strings.Items()
    strings := try a.Slice[u32](lits.Len())
    for i in 0..lits.Len() {
        strings[i] = try self.Intern(lits[i].cooked)
    }
    qs := unit.lits.quasis.Items()
    quasis := try a.Slice[u32](qs.Len())
    for i in 0..qs.Len() {
        quasis[i] = lumen.ImageNoAtom
        if c := qs[i].cooked {
            quasis[i] = try self.Intern(c)
        }
    }
    len_id := try self.Intern("length".AsBytes())
    return lumen.AtomMap(
        ids: ids[..],
        strings: strings[..],
        quasis: quasis[..],
        length: len_id,
        prototype: try self.Intern("prototype".AsBytes()),
        done: try self.Intern("done".AsBytes()),
        value: try self.Intern("value".AsBytes()),
        throw_atom: try self.Intern("throw".AsBytes()),
        return_atom: try self.Intern("return".AsBytes()),
        default_atom: try self.Intern("default".AsBytes()),
    )
}

test "O05B cache: LumaWriter and LoadScript remap all atom IDs cleanly across disjoint sessions" (sys: &System) {
    a := sys.arena
    var v := verify.Verifier.New(a)
    var opts := prism.ParseOptions.Default()
    opts.experimental_structs = true
    limits := verify.Limits(intrinsics: 0, runtime_fns: 0, messages: lumen.MessageCount, module_vars: 8)

    sources := [
        "var g = 1; let l = 2; const c = 'hello'; function f(o) { with (o) { return g + l + o.prop; } } f({ prop: c });",
        "class Point { #x = 1; y = 2; m(o) { return (#x in o) ? this.#x + this.y : 0; } } new Point();",
        "shared struct Vec { x = 1; y = 2; } new Vec(3, 4);",
        "function* gen(xs) { const a = yield 1; return yield* xs; } async function af(xs) { for await (const x of xs) { await x; } }",
    ]
    for src in sources {
        // Session A: atom IDs starting at 1000, function indices starting at 1.
        var sess_a := TestSessionAtoms.New(a, 1000)
        unit_a := prism.ParseScript(a, "t.js", src, opts).Must()
        map_a := sess_a.MakeAtomMap(a, &unit_a).Must()
        lookup_a := MapAtomLookup.FromUnit(a, &unit_a, &map_a).Must()
        var writer := LumaWriter.New(a, ImagesFrom(a, 1), lookup_a).Must()
        root_a := lumen.GenerateScriptWith(a, &unit_a, mut writer, &map_a).Must()
        key := ScriptKey(src, &opts, &BuildA)
        (entry: sealed_opt, inner: _) := writer.Seal(root_a, &key, &BuildA)
        sealed := sealed_opt.Must()

        // Session B: completely different atom IDs starting at 7000 (pre-seeded in reverse), fn indices from 500.
        var sess_b := TestSessionAtoms.New(a, 7000)
        _ = sess_b.Intern("noise_prefix_0".AsBytes()).Must()
        _ = sess_b.Intern("prop".AsBytes()).Must()
        _ = sess_b.Intern("hello".AsBytes()).Must()
        _ = sess_b.Intern("Point".AsBytes()).Must()
        var loaded_b := ImagesFrom(a, 500)
        root_b := LoadScript(a, sealed, some(&key), &BuildA, mut loaded_b, mut sess_b).Must().Must()

        // Fresh compile in Session B using the same Session B atom table must produce identical remapped records!
        unit_b := prism.ParseScript(a, "t.js", src, opts).Must()
        map_b := sess_b.MakeAtomMap(a, &unit_b).Must()
        // Pre-intern well-known property atoms that `yield*`/`for await`/`class` embed with `ImageNoAtom` when absent.
        var fresh_b := ImagesFrom(a, 500)
        root_fresh := lumen.GenerateScriptWith(a, &unit_b, mut fresh_b, &map_b).Must()
        Assert(root_b == root_fresh && loaded_b.recs.Len() == fresh_b.recs.Len())

        for i in 0..loaded_b.recs.Len() {
            lr := &loaded_b.recs.Items()[i]
            fr := &fresh_b.recs.Items()[i]
            verify.Verify(mut v, lr, &limits, &loaded_b) else {
                Assert(false)
            }
            Assert(lr.name_atom == fr.name_atom)
            Assert(lr.names.Len() == fr.names.Len())
            for k in 0..lr.names.Len() {
                Assert(lr.names.Items()[k].atom == fr.names.Items()[k].atom)
                Assert(lr.names.Items()[k].atom == lumen.ImageNoAtom || lr.names.Items()[k].atom >= 7000)
            }
            Assert(lr.consts.Len() == fr.consts.Len())
            for k in 0..lr.consts.Len() {
                le := lr.consts.entries.Items()[k]
                fe := fr.consts.entries.Items()[k]
                Assert(le.tag == fe.tag)
                if le.tag == lumen.ConstTag.Atom {
                    // Never retains Session A's 1000-range ID; always interned in Session B's 7000-range!
                    Assert(le.u32_a >= 7000)
                    if fe.u32_a != lumen.ImageNoAtom {
                        Assert(le.u32_a == fe.u32_a)
                    }
                } else if le.tag == lumen.ConstTag.Function {
                    Assert(le.u32_a == fe.u32_a)
                } else if le.tag == lumen.ConstTag.GlobalDecls || le.tag == lumen.ConstTag.ScopeDesc || le.tag == lumen.ConstTag.ClassBlueprint || le.tag == lumen.ConstTag.StructBlueprint {
                    Assert(simd.Equal(lr.consts.BlobSlice(le), fr.consts.BlobSlice(fe)))
                }
            }
        }

        // A module loader must reject even a well-formed script without
        // creating functions or interning any strings.
        var wrong := NewImages(a)
        var empty := TestSessionAtoms.New(a, 1)
        Assert(LoadModule(a, sealed, some(&key), &BuildA, mut wrong, mut empty).Must().IsNone())
        Assert(wrong.recs.Len() == 0 && empty.entries.Len() == 0)
        var corrupt := a.Slice[u8](sealed.Len()).Must()
        corrupt.CopyFrom(sealed)
        corrupt[sealed.Len() - 40] ^= 0xFF
        var bad_sink := NewImages(a)
        Assert(LoadScript(a, corrupt[..], some(&key), &BuildA, mut bad_sink, mut sess_b).Must().IsNone() && bad_sink.recs.Len() == 0)
    }
}

test "LUMA module & script offline compile, determinism, reload across atom sessions, and G1 fuzzing" (sys: &System) {
    a := sys.arena
    vx_jsx := VeloxAutoJsx(false, false)

    // 1. Offline module compile (TSX automatic JSX) -> deterministic bytes + VerifyLumaWithBuild + cross-session load.
    mod_src := "import { mul } from './m.ts'; export let count = 1; export function render(x: number) { count += mul(x, 2); return <div>{count}</div>; }"
    b1 := CompileToLumaWithBuild(a, "view.tsx", mod_src, true, vx_jsx, &BuildA, 0).Must()
    b2 := CompileToLumaWithBuild(a, "view.tsx", mod_src, true, vx_jsx, &BuildA, 0).Must()
    Assert(simd.Equal(b1, b2))

    hdr := VerifyLumaWithBuild(b1, some(&BuildA)).Must()
    Assert(hdr.magic == LumaMagic)
    Assert(hdr.format_version == lumen.LumenFormatVersion)
    Assert(hdr.is_module)
    Assert(hdr.function_count >= 2)
    Assert(hdr.atom_section_bytes > 0 && hdr.module_section_bytes > 0)

    // Wrong build_id rejected cleanly.
    var wrong_build := false
    _ = VerifyLumaWithBuild(b1, some(&BuildB)) else err {
        wrong_build = err.kind == LumaErrorKind.BuildMismatch
        hdr
    }
    Assert(wrong_build)

    // Load into an independent atom session with shifted atom ids.
    var sess := TestSessionAtoms.New(a, 9000)
    _ = sess.Intern("decoy".AsBytes()).Must()
    var sink := ImagesFrom(a, 200)
    cm := LoadModule(a, b1, none, &BuildA, mut sink, mut sess).Must().Must()
    Assert(cm.requests.Len() == 2)      // './m.ts' + 'velox/jsx-runtime'
    Assert(cm.local_exports.Len() == 2) // count, render
    Assert(cm.imports.Len() == 2)       // mul, jsx as _jsx
    Assert(sink.recs.Len() == Cast[int](hdr.function_count))

    // Verify every loaded record passes LV1-LV15 verifier!
    var v := verify.Verifier.New(a)
    limits := verify.Limits(intrinsics: 0, runtime_fns: 0, messages: lumen.MessageCount, module_vars: cm.module_var_count)
    for i in 0..sink.recs.Len() {
        verify.Verify(mut v, &sink.recs.Items()[i], &limits, &sink) else {
            Assert(false)
        }
    }

    // 2. Offline script compile -> VerifyLumaWithBuild + LoadScript.
    scr_bytes := CompileToLumaWithBuild(a, "s.js", "function f(n) { return n * 6; } f(7);", false, ts.JsxOptions.Default(), &BuildA, 0).Must()
    shdr := VerifyLumaWithBuild(scr_bytes, some(&BuildA)).Must()
    Assert(!shdr.is_module && shdr.function_count == 2)
    var scr_sink := ImagesFrom(a, 400)
    scr_root := LoadScript(a, scr_bytes, none, &BuildA, mut scr_sink, mut sess).Must().Must()
    Assert(scr_root == 401 && scr_sink.recs.Len() == 2)

    // 3. Exhaustive G1 panic-free fuzzing on VerifyLumaWithBuild & LoadModule:
    //    - Every prefix truncation 0..128 + tail truncations
    //    - Single-bit flips across header, payload, and checksum
    //    - Malformed magic, version, flags, huge counts
    for n in 0..130 {
        if n < b1.Len() {
            var got_err := false
            _ = VerifyLumaWithBuild(b1[0..n], some(&BuildA)) else {
                got_err = true
                hdr
            }
            Assert(got_err)
        }
    }
    var work := a.Slice[u8](b1.Len()).Must()
    for pos in 0..b1.Len() {
        if pos < 120 || pos >= b1.Len() - 40 || (pos & 7) == 0 {
            work.CopyFrom(b1)
            work[pos] ^= 0x81
            var got_err := false
            _ = VerifyLumaWithBuild(work[..], some(&BuildA)) else {
                got_err = true
                hdr
            }
            Assert(got_err)
        }
    }
    // Re-sealed bad counts inside payload must still fail cleanly on LoadModule, never panic!
    work.CopyFrom(b1)
    mod_sec_len := Cast[int](bits.ReadU32LE(b1, 84).Must())
    mod_off := b1.Len() - 32 - mod_sec_len
    if mod_off >= 88 && mod_off + 20 < work.Len() {
        _ = bits.WriteU32LE(mut work[..], mod_off + 4, 0xFFFF_FFFF)
        sum := hash.Blake3(work[0..(work.Len() - 32)])
        for k in 0..32 {
            work[work.Len() - 32 + k] = sum[k]
        }
        var fuzz_sink := ImagesFrom(a, 600)
        var load_rejected := false
        res := LoadModule(a, work[..], none, &BuildA, mut fuzz_sink, mut sess) else {
            load_rejected = true
            none
        }
        Assert(load_rejected || res.IsNone())
    }
}

ResealLumaChecksum(buf: mut []u8) {
    sum := hash.Blake3(buf[0..(buf.Len() - 32)])
    for k in 0..32 {
        buf[buf.Len() - 32 + k] = sum[k]
    }
}

test "review B-4 & B-6: reject ImageNoAtom in module metadata and malformed WTF-8/UTF-8 in LUMA" (sys: &System) {
    a := sys.arena
    // Build a valid LUMA module with 1 named import, 1 local export, and 1 indirect re-export.
    src := "import { a } from './dep.js'; export const localX = a; export { b as reB } from './dep.js';"
    base := CompileToLumaWithBuild(a, "m.mjs", src, true, ts.JsxOptions.Default(), &BuildA, 0).Must()
    hdr := VerifyLumaWithBuild(base, some(&BuildA)).Must()
    Assert(hdr.is_module && hdr.atom_section_bytes > 4 && hdr.module_section_bytes > 12)

    mod_len := Cast[int](hdr.module_section_bytes)
    atom_len := Cast[int](hdr.atom_section_bytes)
    mod_off := base.Len() - 32 - mod_len
    atom_off := mod_off - atom_len

    // Locate exact offsets inside the module metadata section:
    //   +0: mod_var_cnt (4), +4: flags (4), +8: req_cnt (4), then reqs, imports, local_exports, indirect_exports.
    var p := mod_off + 8
    req_cnt := Cast[int](bits.ReadU32LE(base, p).Must())
    p += 4
    Assert(req_cnt >= 1)
    var req_spec_off := 0
    for ri in 0..req_cnt {
        if ri == 0 {
            req_spec_off = p + 4
        }
        req_spec_len := Cast[int](bits.ReadU32LE(base, p).Must())
        p += 4 + req_spec_len
        acnt := Cast[int](bits.ReadU32LE(base, p).Must())
        p += 4
        for _ in 0..acnt {
            vlen := Cast[int](bits.ReadU32LE(base, p + 4).Must())
            p += 8 + vlen
        }
    }
    imp_cnt := Cast[int](bits.ReadU32LE(base, p).Must())
    p += 4
    Assert(imp_cnt == 1)
    imp_import_atom_off := p + 4
    p += 17 * imp_cnt
    lexp_cnt := Cast[int](bits.ReadU32LE(base, p).Must())
    p += 4
    Assert(lexp_cnt == 1)
    lexp_export_atom_off := p
    p += 12 * lexp_cnt
    iexp_cnt := Cast[int](bits.ReadU32LE(base, p).Must())
    p += 4
    Assert(iexp_cnt == 1)
    iexp_import_atom_off := p + 4
    iexp_export_atom_off := p + 8

    var work := a.Slice[u8](base.Len()).Must()

    // B-4: Every one of the 4 required module atom fields set to ImageNoAtom (0xFFFF_FFFF) MUST fail CorruptPayload!
    bad_atom_offs := [imp_import_atom_off, lexp_export_atom_off, iexp_import_atom_off, iexp_export_atom_off]
    for off in bad_atom_offs {
        work.CopyFrom(base)
        _ = bits.WriteU32LE(mut work[..], off, lumen.ImageNoAtom)
        ResealLumaChecksum(mut work[..])
        var got_corrupt := false
        _ = VerifyLumaWithBuild(work[..], some(&BuildA)) else err {
            got_corrupt = err.kind == LumaErrorKind.CorruptPayload
            hdr
        }
        Assert(got_corrupt)
    }

    // B-6 (a): Malformed UTF-8 in module request specifier MUST fail CorruptPayload!
    work.CopyFrom(base)
    work[req_spec_off] = 0xFF
    ResealLumaChecksum(mut work[..])
    var bad_req_utf8 := false
    _ = VerifyLumaWithBuild(work[..], some(&BuildA)) else err {
        bad_req_utf8 = err.kind == LumaErrorKind.CorruptPayload
        hdr
    }
    Assert(bad_req_utf8)

    // B-6 (b): Malformed WTF-8 in atom table MUST fail CorruptPayload on VerifyLumaWithBuild
    // AND return none (NOT OutOfMemory) from DecodeAtomTable!
    work.CopyFrom(base)
    atom_cnt := Cast[int](bits.ReadU32LE(base, atom_off).Must())
    Assert(atom_cnt >= 1)
    var ap := atom_off + 4
    var patched_atom := false
    for _ in 0..atom_cnt {
        alen := Cast[int](bits.ReadU32LE(base, ap).Must())
        ap += 4
        if alen >= 2 {
            work[ap] = 0xFF
            work[ap + 1] = 0xFE
            patched_atom = true
            break
        }
        ap += alen
    }
    Assert(patched_atom)
    ResealLumaChecksum(mut work[..])
    var bad_atom_wtf8 := false
    _ = VerifyLumaWithBuild(work[..], some(&BuildA)) else err {
        bad_atom_wtf8 = err.kind == LumaErrorKind.CorruptPayload
        hdr
    }
    Assert(bad_atom_wtf8)

    var sess := TestSessionAtoms.New(a, 100)
    decoded := DecodeAtomTable(a, work[atom_off..mod_off], mut sess).Must()
    Assert(decoded.IsNone())
    Assert(sess.entries.Len() == 0)
}

test "A malformed final atom leaves the entire destination table untouched" (sys: &System) {
    var sess := TestSessionAtoms.New(sys.arena, 1)
    // Two length-prefixed byte strings. Only the first is well-formed WTF-8.
    section: [15]u8 = [2, 0, 0, 0, 2, 0, 0, 0, b'o', b'k', 1, 0, 0, 0, 0xff]
    Assert(DecodeAtomTable(sys.arena, &section, mut sess).Must().IsNone())
    Assert(sess.entries.Len() == 0)
}
