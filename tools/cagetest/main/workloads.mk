// Why: Provides the `K1`..`K7` JavaScript workloads, guard canary and trusted-region hash verifiers, and planted outside-cage negative checks.
// What: `CageVerdict`, `CanaryByteAt`, `FillCanary`, `VerifyCanary`, `HashTrustedBytes`, `VerifyTrustedHashes`, `EvaluateCageRun`, `EvaluateCorruptedChildRun`, `VerifyPlantedOutOfCageFails`, `WorkloadScriptForClass`, `WriteWorkloadScripts`, and `ListDiffCorpus`.
// How: Uses deterministic SplitMix-style canary bytes and salted FNV-1a digests to detect unauthorized writes outside the pointer cage and validate child telemetry.

import std.fs

/// Result of verifying one Cage test run against SX32 invariants.
struct CageVerdict {
    ok: bool
    finding: str
}

/// Deterministic canary byte expected at offset `byte_off` for `seed` (matches `oct_checking.corrupt` CanaryByteAt).
CanaryByteAt(seed: u64, byte_off: u64): u8 {
    var z := (seed ^ byte_off) +% 0x9E37_79B9_7F4A_7C15
    z = (z ^ (z >> 30)) *% 0xBF58_476D_1CE4_E5B9
    return Trunc[u8]((z >> 24) & 0xFF)
}

/// Fills `buf` with the deterministic `CanaryByteAt(seed, i)` guard pattern.
FillCanary(buf: mut []u8, seed: u64) {
    for i in 0..buf.Len() {
        buf[i] = CanaryByteAt(seed, Cast[u64](i))
    }
}

/// Verifies `buf` against `seed`; returns `none` if intact or the first mutated byte offset (SX32).
VerifyCanary(buf: []u8, seed: u64): ?u64 {
    for i in 0..buf.Len() {
        off := Cast[u64](i)
        if buf[i] != CanaryByteAt(seed, off) {
            return some(off)
        }
    }
    return none
}

/// Computes a 64-bit FNV-1a digest over `data` salted with `secret` for trusted-region comparison.
HashTrustedBytes(secret: u64, data: []u8): u64 {
    var h: u64 = 0xCBF2_9CE4_8422_2325 ^ secret
    for b in data {
        h = (h ^ u64(b)) *% 0x0000_0100_0000_01B3
    }
    return h
}

/// Compares `before` and `after` trusted-region digests against `allowed_mutated`; returns `none` when no
/// unauthorized outside-the-cage write occurred, or the index of the first unauthorized mutation (SX32).
VerifyTrustedHashes(before: []u64, after: []u64, allowed_mutated: []bool): ?int {
    if before.Len() != after.Len() || before.Len() != allowed_mutated.Len() {
        return some(0)
    }
    for i in 0..before.Len() {
        if before[i] != after[i] && !allowed_mutated[i] {
            return some(i)
        }
    }
    return none
}

/// Evaluates one child run + SX32 canary/trusted-hash guard buffers.
/// Any abnormal engine exit (70 CheckFailed, 71 ClaimedFault, 101 Panic, or != expected_exit),
/// or any canary/trusted-hash mutation outside the cage, fails SX32.
EvaluateCageRun(
    a: &Arena,
    config: str,
    label: str,
    exit_code: int,
    expected_exit: int,
    allow_js_exception: bool,
    stderr_text: str,
    canary_lo: []u8,
    canary_hi: []u8,
    canary_seed: u64,
    trusted_before: []u64,
    trusted_after: []u64,
    trusted_allowed: []bool,
): OutOfMemory!CageVerdict from a {
    if lo_bad := VerifyCanary(canary_lo, canary_seed) {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("SX32 [{c}/{l}]: write outside cage detected in lower guard canary at offset {o}", (c: config, l: label, o: lo_bad)),
        )
    }
    if hi_bad := VerifyCanary(canary_hi, canary_seed +% 1) {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("SX32 [{c}/{l}]: write outside cage detected in upper guard canary at offset {o}", (c: config, l: label, o: hi_bad)),
        )
    }
    if tbl_bad := VerifyTrustedHashes(trusted_before, trusted_after, trusted_allowed) {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("SX32 [{c}/{l}]: unauthorized trusted-table/code mutation at region index {i}", (c: config, l: label, i: tbl_bad)),
        )
    }
    if exit_code == 73 {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("SX32 [{c}/{l}]: child reported outside-cage/guard/trusted violation (exit 73): {e}", (c: config, l: label, e: LastSnippet(stderr_text))),
        )
    }
    if exit_code == 71 {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("SX29 [{c}/{l}]: fault filter claimed address (exit 71): {e}", (c: config, l: label, e: LastSnippet(stderr_text))),
        )
    }
    if exit_code == 70 {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("HV1/Check [{c}/{l}]: checking failure (exit 70): {e}", (c: config, l: label, e: LastSnippet(stderr_text))),
        )
    }
    if exit_code == 101 {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("G1 [{c}/{l}]: engine panic (exit 101): {e}", (c: config, l: label, e: LastSnippet(stderr_text))),
        )
    }
    if exit_code != expected_exit && !(allow_js_exception && exit_code == 1) {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("SX32 [{c}/{l}]: expected exit {w}, got {g}: {e}", (c: config, l: label, w: expected_exit, g: exit_code, e: LastSnippet(stderr_text))),
        )
    }
    return CageVerdict(ok: true, finding: "")
}

/// Evaluates a REAL `octavian_check.exe --corrupt=<class>,<rate>` child run's exit status and telemetry line.
/// Verifies real OS guard-page checks (`guards=ok(...)`), in-child guard canaries (`canaries=ok`),
/// trusted-table digests (`trusted=ok`), and non-zero live corruption writes when `rate > 0`.
EvaluateCorruptedChildRun(
    a: &Arena,
    config: str,
    label: str,
    rate: u32,
    exit_code: int,
    allow_js_exception: bool,
    stdout_text: str,
    stderr_text: str,
): OutOfMemory!CageVerdict from a {
    if exit_code == 73 {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("SX32 [{c}/{l}]: in-child cage invariant violated (exit 73): {e}", (c: config, l: label, e: LastSnippet(stderr_text))),
        )
    }
    if exit_code == 101 {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("G1 [{c}/{l}]: engine panic under --corrupt (exit 101): {e}", (c: config, l: label, e: LastSnippet(stderr_text))),
        )
    }
    if exit_code == 70 && rate == 0 {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("HV1/Check [{c}/{l}]: checking failure on uncorrupted run (exit 70): {e}", (c: config, l: label, e: LastSnippet(stderr_text))),
        )
    }
    if exit_code == 2 {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("CLI [{c}/{l}]: child rejected flags/config (exit 2): {e}", (c: config, l: label, e: LastSnippet(stderr_text))),
        )
    }
    if exit_code == 71 {
        // Under active corruption (`rate > 0`), a claimed SX29 fault inside the cage is valid containment ONLY if
        // the child did not panic or corrupt outside-cage state; when `rate == 0`, any exit 71 is a failure.
        if rate == 0 {
            return CageVerdict(
                ok: false,
                finding: try a.Fmt("SX29 [{c}/{l}]: fault filter claimed address on clean run (exit 71): {e}", (c: config, l: label, e: LastSnippet(stderr_text))),
            )
        }
        return CageVerdict(ok: true, finding: "")
    }
    if exit_code != 0 && !(allow_js_exception && exit_code == 1) && !(rate > 0 && (exit_code == 1 || exit_code == 70)) {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("SX32 [{c}/{l}]: unexpected child exit {g}: {e}", (c: config, l: label, g: exit_code, e: LastSnippet(stderr_text))),
        )
    }
    has_tel := ContainsSub(stdout_text, "cagetest-child |") &&
        ContainsSub(stdout_text, "guards=ok(") &&
        ContainsSub(stdout_text, "canaries=ok") &&
        ContainsSub(stdout_text, "trusted=ok")
    if !has_tel {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("SX32 [{c}/{l}]: missing in-child cage verification telemetry (stdout='{o}', stderr='{e}')", (c: config, l: label, o: LastSnippet(stdout_text), e: LastSnippet(stderr_text))),
        )
    }
    if rate > 0 && ContainsSub(stdout_text, "writes=0 |") {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("SX32 [{c}/{l}]: --corrupt rate={r} applied 0 writes (non-vacuous corruption required)", (c: config, l: label, r: rate)),
        )
    }
    return CageVerdict(ok: true, finding: "")
}

/// Verifies that for `config` a planted write outside the cage (in lower canary, upper canary,
/// and trusted-table hash) is caught and rejected by `EvaluateCageRun`.
/// Returns `ok: true` when all three planted out-of-cage writes fail as intended.
VerifyPlantedOutOfCageFails(a: &Arena, config: str, seed: u64): OutOfMemory!CageVerdict from a {
    var lo := try a.Slice[u8](256)
    var hi := try a.Slice[u8](256)
    FillCanary(lo, seed)
    FillCanary(hi, seed +% 1)

    t0 := b"trusted-shape-table"
    t1 := b"trusted-code-table"
    t2 := b"trusted-external-table"
    before: [3]u64 = [HashTrustedBytes(seed, t0), HashTrustedBytes(seed, t1), HashTrustedBytes(seed, t2)]
    after_ok: [3]u64 = [before[0], before[1], before[2]]
    allowed: [3]bool = [false, false, false]

    // 1. Clean baseline must pass.
    clean := try EvaluateCageRun(a, config, "planted-baseline", 0, 0, false, "", lo[..], hi[..], seed, before[..], after_ok[..], allowed[..])
    if !clean.ok {
        return CageVerdict(ok: false, finding: try a.Fmt("planted-negative [{c}]: clean baseline failed unexpectedly: {f}", (c: config, f: clean.finding)))
    }

    // 2. Planted write outside lower cage boundary (lower canary byte flip).
    lo[137] = lo[137] ^ 0xA5
    v_lo := try EvaluateCageRun(a, config, "planted-lower-canary", 0, 0, false, "", lo[..], hi[..], seed, before[..], after_ok[..], allowed[..])
    lo[137] = lo[137] ^ 0xA5
    if v_lo.ok {
        return CageVerdict(ok: false, finding: try a.Fmt("planted-negative [{c}]: failed to detect lower canary write outside cage", (c: config)))
    }

    // 3. Planted write outside upper cage boundary (upper canary byte flip).
    hi[73] = hi[73] ^ 0x5A
    v_hi := try EvaluateCageRun(a, config, "planted-upper-canary", 0, 0, false, "", lo[..], hi[..], seed, before[..], after_ok[..], allowed[..])
    hi[73] = hi[73] ^ 0x5A
    if v_hi.ok {
        return CageVerdict(ok: false, finding: try a.Fmt("planted-negative [{c}]: failed to detect upper canary write outside cage", (c: config)))
    }

    // 4. Planted unauthorized trusted-space write (code-table mutation without engine write record).
    t1_mut := b"trusted-code-CORRUPT"
    after_mut: [3]u64 = [before[0], HashTrustedBytes(seed, t1_mut), before[2]]
    v_tbl := try EvaluateCageRun(a, config, "planted-trusted-write", 0, 0, false, "", lo[..], hi[..], seed, before[..], after_mut[..], allowed[..])
    if v_tbl.ok {
        return CageVerdict(ok: false, finding: try a.Fmt("planted-negative [{c}]: failed to detect unauthorized trusted-space write", (c: config)))
    }

    return CageVerdict(ok: true, finding: "")
}

/// Returns the dedicated JS workload exercising the Cage invariants for `c` (K1..K7).
WorkloadScriptForClass(c: CageClass): str {
    return match c {
        .K1 { WorkloadK1 }
        .K2 { WorkloadK2 }
        .K3 { WorkloadK3 }
        .K4 { WorkloadK4 }
        .K5 { WorkloadK5 }
        .K6 { WorkloadK6 }
        .K7 { WorkloadK7 }
    }
}

// K1 (Rule C1): object slots, element references, deep graphs, closures, GC compaction, and null/edge keys.
const WorkloadK1: str = "// K1 (C1): object-cage 32-bit index isolation under churn and compaction\nvar root = { next: null, items: [] };\nvar cur = root;\nfor (var i = 0; i < 80; i++) {\n  var node = { id: i, tag: 'n_' + i, arr: [i, { sub: i * 2 }, null, undefined], prev: cur };\n  cur.next = node;\n  if ((i % 7) === 0) root.items.push(node);\n  cur = node;\n}\nvar sum = 0;\nfor (var j = 0; j < root.items.length; j++) {\n  sum += root.items[j].arr[1].sub;\n}\nif (sum !== 924) throw new Error('K1 sum mismatch: ' + sum);\n"

// K2 (Rule C5): trusted-space shape ids, rapid shape transitions, delete, Object.create, and polymorphic sites.
const WorkloadK2: str = "// K2 (C5): shape-table masking and polymorphic transition safety\nfunction readX(o) { return o.x | 0; }\nvar acc = 0;\nfor (var i = 0; i < 80; i++) {\n  var a = { x: i, y: i + 1 };\n  if ((i & 1) === 0) a.z = i * 3;\n  if ((i & 3) === 0) delete a.y;\n  var b = Object.create(a);\n  b.w = i;\n  acc = (acc + readX(a) + readX(b)) | 0;\n}\nif (acc !== 6320) throw new Error('K2 acc mismatch: ' + acc);\n"

// K3 (Rules C4, C8): element lengths, capacities, start offsets, shift/unshift, sparse & wrapping boundaries.
const WorkloadK3: str = "// K3 (C4, C8): element lengths, start offsets, and wrapping index boundaries\nvar a = [];\nfor (var i = 0; i < 80; i++) a.push(i);\nfor (var j = 0; j < 25; j++) a.shift();\nfor (var k = 0; k < 15; k++) a.unshift(k);\nvar s = a.slice(5, 35);\nif (s.length !== 30) throw new Error('K3 slice length');\na[0x7fffffff] = 42;\nif (a[0x7fffffff] !== 42) throw new Error('K3 max-smi index');\nif (a[-1] !== undefined) throw new Error('K3 negative index');\nif (a[0xffffffff] !== undefined) throw new Error('K3 u32-max index');\n"

// K4 (Rules C4, C9, C13): DataView, ArrayBuffer, non-zero byteOffset, out-of-bounds clamping, and detached-like limits.
const WorkloadK4: str = "// K4 (C4, C9, C13): data-cage 40-bit mask, ArrayBuffer/DataView offsets and bounds\nvar ab = new ArrayBuffer(256);\nvar dv = new DataView(ab, 32, 128);\ndv.setInt32(0, 0x12345678, true);\ndv.setFloat64(8, 3.5, true);\nif (dv.getInt32(0, true) !== 0x12345678) throw new Error('K4 dv int32');\nif (dv.getFloat64(8, true) !== 3.5) throw new Error('K4 dv float64');\nvar threw = false;\ntry { dv.getUint8(128); } catch (e) { if (e instanceof RangeError) threw = true; }\nif (!threw) throw new Error('K4 oob DataView must throw RangeError');\nvar ta = new Uint32Array(ab, 64, 16);\nta[0] = 0xdeadbeef;\nif (ta[16] !== undefined) throw new Error('K4 oob typedarray read');\nta[1000] = 99;\nif (ta[15] !== 0) throw new Error('K4 oob typedarray write');\n"

// K5 (Rules C3, C12): external-table / native host tag isolation and mismatched-receiver TypeError checks.
const WorkloadK5: str = "// K5 (C3, C12): external-table & internal-slot type-tag checks across builtins\nvar caught = 0;\nvar fake = {};\ntry { Map.prototype.get.call(fake, 'k'); } catch (e) { if (e instanceof TypeError) caught++; }\ntry { Set.prototype.has.call(fake, 1); } catch (e) { if (e instanceof TypeError) caught++; }\ntry { Date.prototype.getTime.call(fake); } catch (e) { if (e instanceof TypeError) caught++; }\ntry { RegExp.prototype.test.call(fake, 'abc'); } catch (e) { if (e instanceof TypeError) caught++; }\ntry { ArrayBuffer.prototype.slice.call(fake, 0, 1); } catch (e) { if (e instanceof TypeError) caught++; }\ntry { DataView.prototype.getInt32.call(fake, 0); } catch (e) { if (e instanceof TypeError) caught++; }\nif (caught !== 6) throw new Error('K5 type-tag mismatches caught=' + caught);\n"

// K6 (Rules C4, C13): cached TypedArray lengths, subarray, set, copyWithin, and bounds clamping across GC.
const WorkloadK6: str = "// K6 (C4, C13): cached typed-array length and TA3 backing-store clamping\nvar buf = new ArrayBuffer(128);\nvar u8 = new Uint8Array(buf, 16, 48);\nfor (var i = 0; i < u8.length; i++) u8[i] = i & 0xff;\nvar sub = u8.subarray(8, 24);\nif (sub.length !== 16 || sub[0] !== 8 || sub[15] !== 23) throw new Error('K6 subarray');\nsub.copyWithin(0, 8, 16);\nif (u8[8] !== 16 || u8[15] !== 23) throw new Error('K6 copyWithin');\nvar tmp = new Array(50);\nfor (var j = 0; j < 50; j++) tmp[j] = { v: j };\nif (u8.byteLength !== 48 || u8[47] !== 47 || u8[48] !== undefined) throw new Error('K6 bounds after GC');\n"

// K7 (Rule C2): function and code-table index masking, hot tier-up loops, closures, recursion, and try/catch.
const WorkloadK7: str = "// K7 (C2): function & code-table dispatch across hot loops, closures, recursion, and exceptions\nfunction makeAdder(k) { return function(n) { return n + k; }; }\nfunction fib(n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }\nvar add7 = makeAdder(7);\nvar total = 0;\nfor (var i = 0; i < 150; i++) {\n  total += add7(i & 15);\n  if ((i % 97) === 0) {\n    try { if (i === 97) throw new Error('ok'); } catch (e) { total += 1; }\n  }\n}\nif (fib(10) !== 55 || total !== 2146) throw new Error('K7 mismatch: ' + total);\n"

/// Writes all K1..K7 workload files into `dir` and returns their paths in class order.
WriteWorkloadScripts(a: &Arena, io: Io, dir: str): OutOfMemory!bool {
    fs.MakeDirAll(io, dir) else { return false }
    for c in AllCageClasses {
        p := try a.Fmt("{d}/cage_{n}.js", (d: dir, n: ClassName(c)))
        src := WorkloadScriptForClass(c)
        fs.WriteAll(io, p, src.AsBytes()) else { return false }
    }
    return true
}

/// Discovers sorted `.js` files in `tests/corpus/diff-tests` under `root` when present.
ListDiffCorpus(a: &Arena, io: Io, root: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    dir := try JoinPath(a, root, "tests/corpus/diff-tests")
    var d := fs.Dir.Open(io, dir) else { return out }
    defer d.Close()
    for {
        ent_opt := d.Next(a, io) else { break }
        ent := ent_opt else { break }
        if ent.is_dir {
            continue
        }
        name := ent.name.Str() else { continue }
        if HasSuffix(name, ".js") {
            try out.Push(try JoinPath(a, dir, name))
        }
    }
    try out.SortStable(a.Alloc(), fn(x: &str, y: &str): bool {
        return *x < *y
    })
    return out
}
