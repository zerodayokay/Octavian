// End-to-end gate tests for D2:
//   1. Tiny pure Wasm-IR leaf inlining into Helios JS O2 (`i32` `(a * 3 + b) ^ 7`, `f64` `sqrt(a*a + b*b)`,
//      and if-converted `Select`) via top-level script-lexical `const e = inst.exports` loops!
//   2. Script-lexical `GetLex` (`GetGlobal`/`SetGlobal` on `script_scope`) promoting out of Glint into Helios O2
//      while preserving TDZ `ReferenceError` checks on uninitialized bindings!
//   3. Swap / cross-instance / JS-closure / WebIDL coercion deopt soundness + `VerifyHeap() == 0`.

import oct_front.wasm
import oct_heap.word
import oct_jit.rt
import oct_platform.fault
import oct_platform.vm
import std.proc

const WasmD2SubprocessMode: str = "oct-d2-wasm-inline"

// Pure scalar Wasm module:
//   0: addMul(a: i32, b: i32) -> i32 = (a * 3 + b) ^ 7
//   1: altMul(a: i32, b: i32) -> i32 = (a * 5 + b) ^ 11
//   2: hypot(a: f64, b: f64) -> f64 = sqrt(a * a + b * b)
//   3: pick(a: i32, b: i32) -> i32 = (a < b) ? (a ^ b) : (a + b)
BuildD2WasmBytes(a: &Arena): []u8 from a {
    var m := E2eWasmBin.New(a)
    m.Bytes(&wasm.WasmMagic)
    m.Bytes(&wasm.WasmVersion1)

    var ts := E2eWasmBin.New(a)
    ts.U32(2)
    ts.FuncType(&[0x7F, 0x7F], &[0x7F]) // 0: (i32, i32) -> i32
    ts.FuncType(&[0x7C, 0x7C], &[0x7C]) // 1: (f64, f64) -> f64
    m.Sec(1, ts.Done())

    var fns := E2eWasmBin.New(a)
    fns.Ops(&[4, 0, 0, 1, 0])
    m.Sec(3, fns.Done())

    var exps := E2eWasmBin.New(a)
    exps.U32(4)
    exps.Export("addMul", 0x00, 0)
    exps.Export("altMul", 0x00, 1)
    exps.Export("hypot", 0x00, 2)
    exps.Export("pick", 0x00, 3)
    m.Sec(7, exps.Done())

    var cs := E2eWasmBin.New(a)
    cs.U32(4)
    // 0: (a * 3 + b) ^ 7
    cs.FuncBodyOps(&[0x00], &[0x20, 0, 0x41, 3, 0x6C, 0x20, 1, 0x6A, 0x41, 7, 0x73])
    // 1: (a * 5 + b) ^ 11
    cs.FuncBodyOps(&[0x00], &[0x20, 0, 0x41, 5, 0x6C, 0x20, 1, 0x6A, 0x41, 11, 0x73])
    // 2: f64.sqrt(a * a + b * b)
    cs.FuncBodyOps(&[0x00], &[0x20, 0, 0x20, 0, 0xA2, 0x20, 1, 0x20, 1, 0xA2, 0xA0, 0x9F])
    // 3: select(a ^ b, a + b, a <s b)
    cs.FuncBodyOps(&[0x00], &[0x20, 0, 0x20, 1, 0x73, 0x20, 0, 0x20, 1, 0x6A, 0x20, 0, 0x20, 1, 0x48, 0x1B])
    m.Sec(10, cs.Done())
    return m.Done()
}

// Second distinct Wasm module with same export name `addMul` returning `a - b` (proves `inst_id` guard deopt!).
BuildD2AltInstBytes(a: &Arena): []u8 from a {
    var m := E2eWasmBin.New(a)
    m.Bytes(&wasm.WasmMagic)
    m.Bytes(&wasm.WasmVersion1)

    var ts := E2eWasmBin.New(a)
    ts.U32(1)
    ts.FuncType(&[0x7F, 0x7F], &[0x7F])
    m.Sec(1, ts.Done())

    var fns := E2eWasmBin.New(a)
    fns.Ops(&[1, 0])
    m.Sec(3, fns.Done())

    var exps := E2eWasmBin.New(a)
    exps.U32(1)
    exps.Export("addMul", 0x00, 0)
    m.Sec(7, exps.Done())

    var cs := E2eWasmBin.New(a)
    cs.U32(1)
    cs.FuncBodyOps(&[0x00], &[0x20, 0, 0x20, 1, 0x6B])
    m.Sec(10, cs.Done())
    return m.Done()
}

BuildD2TestJs(a: &Arena): str from a {
    var out := List[u8].New(a)
    AppendUint8ArrayJs(mut out, "__d2Bytes", BuildD2WasmBytes(a))
    AppendUint8ArrayJs(mut out, "__d2AltBytes", BuildD2AltInstBytes(a))
    lines: [32]str = [
        "const inst = new WebAssembly.Instance(new WebAssembly.Module(__d2Bytes));",
        "const instAlt = new WebAssembly.Instance(new WebAssembly.Module(__d2AltBytes));",
        "const e = inst.exports;",
        "let sum = 0;",
        "for (let i = 0; i < 20000; i++) { sum = (sum + e.addMul(i, 5)) | 0; }",
        "let expectSum = 0;",
        "for (let i = 0; i < 20000; i++) { expectSum = (expectSum + ((Math.imul(i, 3) + 5) ^ 7)) | 0; }",
        "let fsum = 0.0;",
        "for (let i = 0; i < 12000; i++) { fsum += e.hypot(3.0, 4.0) + e.pick(i & 7, 4); }",
        "let expectFsum = 0.0;",
        "for (let i = 0; i < 12000; i++) { const x = i & 7; expectFsum += 5.0 + ((x < 4) ? (x ^ 4) : (x + 4)); }",
        "function callHolder(h, a, b) { return h.fn(a, b); }",
        "const holder = { fn: e.addMul };",
        "let hsum = 0;",
        "for (let i = 0; i < 10000; i++) { hsum = (hsum + callHolder(holder, i, 5)) | 0; }",
        "let expectHsum = 0;",
        "for (let i = 0; i < 10000; i++) { expectHsum = (expectHsum + ((Math.imul(i, 3) + 5) ^ 7)) | 0; }",
        "// Swap target to different func_idx on same instance -> must deopt and compute altMul!",
        "holder.fn = e.altMul;",
        "const rAltFunc = callHolder(holder, 10, 3);",
        "// Swap target to different Wasm instance with same func_idx=0 -> must deopt on inst_id guard!",
        "holder.fn = instAlt.exports.addMul;",
        "const rAltInst = callHolder(holder, 10, 3);",
        "// Swap target to plain JS function -> must deopt cleanly!",
        "holder.fn = (a, b) => a + b + 1000;",
        "const rJsFn = callHolder(holder, 10, 3);",
        "// Restore Wasm export and test WebIDL coercion deopt + f64 NaN canonicalization!",
        "holder.fn = e.addMul;",
        "const rCoerce = callHolder(holder, { valueOf() { return 4; } }, '5');",
        "const rNan = Number.isNaN(e.hypot(NaN, 1.0));",
        "(sum === expectSum && fsum === expectFsum && hsum === expectHsum && rAltFunc === ((10 * 5 + 3) ^ 11) && rAltInst === 7 && rJsFn === 1013 && rCoerce === ((4 * 3 + 5) ^ 7) && rNan) ? 1 : 0;",
        "",
    ]
    for ln in lines {
        out.Extend(ln.AsBytes()) else {}
        out.Push(0x0A) else {}
    }
    return str.From(out.Done()[..]) else { "" }
}

const D2TdzScript1: str = "function readLate() { return lateConst + 1; } var tdzOk = false; try { readLate(); } catch (e) { tdzOk = (e instanceof ReferenceError); } const lateConst = 41; var sumLate = 0; for (var k = 0; k < 8000; k++) { sumLate += readLate(); } (tdzOk && sumLate === 8000 * 42) ? 1 : 0;"

view struct WasmD2State {
    a: &Arena
    status: int
}

view struct WasmD2Entry {
    a: &Arena
    stage: int
    ok: bool
}

WasmD2Enter(w: mut Inside, st: mut WasmD2Entry) {
    st.stage = 1
    src := BuildD2TestJs(st.a)
    r1 := w.Eval("d2-wasm-inline.js", src) else { return }
    if w.TakeException() != word.Undefined || r1 != word.BoxInt32(1) {
        st.stage = 2
        return
    }
    st.stage = 3
    ts := w.TierStats() else { return }
    ws := w.WasmStats() else { return }
    if rt.IsJsJitSupported() {
        if ts.helios_entries == 0 || ws.inlined_sites == 0 {
            st.stage = 4
            return
        }
    }
    // Verify top-level script-lexical TDZ check + Helios O2 promotion after initialization!
    st.stage = 5
    r2 := w.Eval("d2-tdz-lex.js", D2TdzScript1) else { return }
    if w.TakeException() != word.Undefined || r2 != word.BoxInt32(1) {
        st.stage = 6
        return
    }
    st.stage = 7
    vf := w.VerifyHeap() else { u32(999) }
    if vf != 0 || w.HeapLost() {
        st.stage = 8
        return
    }
    st.ok = true
}

WasmD2Root(e: mut Engine, sc: &Scope, st: mut WasmD2State) {
    _ = sc
    before := e.LiveReservations()
    var cl := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.status = 11
        return
    }
    var entry := WasmD2Entry(a: st.a, stage: 0, ok: false)
    leak := cl.Enter(&*e, st.a, none, mut entry, WasmD2Enter) else {
        cl.Close(e)
        st.status = 12
        return
    }
    cl.Close(e)
    if !entry.ok {
        st.status = 20 + entry.stage
        return
    }
    if vm.CodeRegionCount() != 0 || fault.TrapSiteCount() != 0 ||
        leak.leaked_blocks != 0 || leak.leaked_bytes != 0 || e.LiveReservations() != before {
        st.status = 13
        return
    }
    st.status = 0
}

test "tiny pure Wasm-IR inlining into Helios O2 + script-lexical GetLex + deopt soundness" (sys: &System) {
    if !rt.IsWasmJitSupported() {
        return
    }
    if sys.args.Len() == 3 && sys.args[2] == WasmD2SubprocessMode {
        var st := WasmD2State(a: sys.arena, status: 1)
        RunWithHeap[mut WasmD2State](sys.arena, sys.heap, sys.io, TierLiveChildOptions(), mut st, WasmD2Root) else {
            proc.Exit(2)
        }
        proc.Exit(st.status)
    }
    out := proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], WasmD2SubprocessMode], b"", 1 << 20) else {
        Assert(false)
        return
    }
    if out.code != 0 {
        sys.Print("child failed with exit code {code}\n", (code: out.code)) else {}
    }
    Assert(out.code == 0)
}
