// Review NB-8 coverage for tiny pure Wasm-IR leaf inlining into Helios JS O2:
// every op family the D2 gate leaves out — `shr_u`/`shl`/`shr_s`, unsigned compares, `rotl`/`rotr` at counts 0, 31,
// 32, 33 and -1, wrapping `add`/`sub`/`mul`, `clz(0)`, `extend8_s`/`extend16_s`, and the `f32` ops (`neg`, `abs`,
// compares, `select`, `convert_i32_u`, `demote`/`promote`) on rounding, signed-zero, NaN and infinity edges. Each op is
// a one-instruction leaf export, called from its own hot loop in its own script, checked call by call against a JS
// reference with `Object.is`, and required to add an inlined site.

import oct_front.wasm
import oct_heap.word
import oct_jit.rt
import oct_platform.fault
import oct_platform.vm
import std.proc

const WasmInlineOpsSubprocessMode: str = "oct-nb8-wasm-inline-ops"

// The number of single-op leaf exports (`WioCases`).
const WioCaseCount: int = 25

// Wasm value-type bytes and the two non-arithmetic opcodes the leaf bodies use.
const WioI32: int = 0x7F
const WioF32: int = 0x7D
const WioF64: int = 0x7C
const WioLocalGet: int = 0x20
const WioSelect: int = 0x1B

// Wasm section ids and the function export kind.
const WioSecType: u8 = 1
const WioSecFunction: u8 = 3
const WioSecExport: u8 = 7
const WioSecCode: u8 = 10
const WioExportFunc: u8 = 0x00

// Function type indexes, in the type section's order.
const WioTypeCount: u32 = 9
const WioTyII: u8 = 0
const WioTyI: u8 = 1
const WioTyF: u8 = 2
const WioTyFFCmp: u8 = 3
const WioTySel: u8 = 4
const WioTyIToF64: u8 = 5
const WioTyIToF32: u8 = 6
const WioTyF64ToF32: u8 = 7
const WioTyF32ToF64: u8 = 8

// Child stages: setup failed, then per case a wrong result (`WioStageWrong + i`) or no inlined site
// (`WioStageNotInlined + i`), then the heap check. The child exits with `WioStatusBase + stage`.
const WioStageSetup: int = 2
const WioStageHeap: int = 4
const WioStageWrong: int = 10
const WioStageNotInlined: int = 40
const WioStatusBase: int = 20

// JS loop bounds per case: iterations per call (all operand pairs of both input arrays several times) and calls.
const WioItersJs: str = "2000"
const WioRoundsJs: str = "20"

// One single-op leaf: its export name, type, opcode, the JS input array, the call's arguments and the JS reference.
struct WioCase {
    name: str
    ty: u8
    op: int
    arr: str
    args: str
    want: str
}

WioCases(): [WioCaseCount]WioCase {
    return [
        WioCase(name: "shrU", ty: WioTyII, op: 0x76, arr: "INTS", args: "a, b", want: "(a >>> b) | 0"),
        WioCase(name: "shl", ty: WioTyII, op: 0x74, arr: "INTS", args: "a, b", want: "a << b"),
        WioCase(name: "shrS", ty: WioTyII, op: 0x75, arr: "INTS", args: "a, b", want: "a >> b"),
        WioCase(
            name: "rotl",
            ty: WioTyII,
            op: 0x77,
            arr: "INTS",
            args: "a, b",
            want: "((a << (b & 31)) | (a >>> ((32 - (b & 31)) & 31))) | 0",
        ),
        WioCase(
            name: "rotr",
            ty: WioTyII,
            op: 0x78,
            arr: "INTS",
            args: "a, b",
            want: "((a >>> (b & 31)) | (a << ((32 - (b & 31)) & 31))) | 0",
        ),
        WioCase(name: "ltU", ty: WioTyII, op: 0x49, arr: "INTS", args: "a, b", want: "(a >>> 0) < (b >>> 0) ? 1 : 0"),
        WioCase(name: "gtU", ty: WioTyII, op: 0x4B, arr: "INTS", args: "a, b", want: "(a >>> 0) > (b >>> 0) ? 1 : 0"),
        WioCase(name: "leU", ty: WioTyII, op: 0x4D, arr: "INTS", args: "a, b", want: "(a >>> 0) <= (b >>> 0) ? 1 : 0"),
        WioCase(name: "geU", ty: WioTyII, op: 0x4F, arr: "INTS", args: "a, b", want: "(a >>> 0) >= (b >>> 0) ? 1 : 0"),
        WioCase(name: "add", ty: WioTyII, op: 0x6A, arr: "INTS", args: "a, b", want: "(a + b) | 0"),
        WioCase(name: "sub", ty: WioTyII, op: 0x6B, arr: "INTS", args: "a, b", want: "(a - b) | 0"),
        WioCase(name: "mul", ty: WioTyII, op: 0x6C, arr: "INTS", args: "a, b", want: "Math.imul(a, b)"),
        WioCase(name: "clz", ty: WioTyI, op: 0x67, arr: "INTS", args: "a", want: "Math.clz32(a)"),
        WioCase(name: "ext8", ty: WioTyI, op: 0xC0, arr: "INTS", args: "a", want: "(a << 24) >> 24"),
        WioCase(name: "ext16", ty: WioTyI, op: 0xC1, arr: "INTS", args: "a", want: "(a << 16) >> 16"),
        WioCase(name: "f32neg", ty: WioTyF, op: 0x8C, arr: "FLTS", args: "a", want: "-Math.fround(a)"),
        WioCase(name: "f32abs", ty: WioTyF, op: 0x8B, arr: "FLTS", args: "a", want: "Math.abs(Math.fround(a))"),
        WioCase(name: "f32lt", ty: WioTyFFCmp, op: 0x5D, arr: "FLTS", args: "a, b", want: "Math.fround(a) < Math.fround(b) ? 1 : 0"),
        WioCase(name: "f32ge", ty: WioTyFFCmp, op: 0x60, arr: "FLTS", args: "a, b", want: "Math.fround(a) >= Math.fround(b) ? 1 : 0"),
        WioCase(name: "f32eq", ty: WioTyFFCmp, op: 0x5B, arr: "FLTS", args: "a, b", want: "Math.fround(a) === Math.fround(b) ? 1 : 0"),
        WioCase(name: "f32sel", ty: WioTySel, op: WioSelect, arr: "FLTS", args: "c, a, b", want: "c !== 0 ? Math.fround(a) : Math.fround(b)"),
        WioCase(name: "f64cvtU", ty: WioTyIToF64, op: 0xB8, arr: "INTS", args: "a", want: "a >>> 0"),
        WioCase(name: "f32cvtU", ty: WioTyIToF32, op: 0xB3, arr: "INTS", args: "a", want: "Math.fround(a >>> 0)"),
        WioCase(name: "demote", ty: WioTyF64ToF32, op: 0xB6, arr: "FLTS", args: "a", want: "Math.fround(a)"),
        WioCase(name: "promote", ty: WioTyF32ToF64, op: 0xBB, arr: "FLTS", args: "a", want: "Math.fround(a)"),
    ]
}

// The module exporting each case as a one-instruction leaf over its parameters.
BuildWioWasmBytes(a: &Arena, cases: &[WioCaseCount]WioCase): []u8 from a {
    var m := E2eWasmBin.New(a)
    m.Bytes(&wasm.WasmMagic)
    m.Bytes(&wasm.WasmVersion1)

    var ts := E2eWasmBin.New(a)
    ts.U32(WioTypeCount)
    ts.FuncType(&[WioI32, WioI32], &[WioI32])         // WioTyII
    ts.FuncType(&[WioI32], &[WioI32])                 // WioTyI
    ts.FuncType(&[WioF32], &[WioF32])                 // WioTyF
    ts.FuncType(&[WioF32, WioF32], &[WioI32])         // WioTyFFCmp
    ts.FuncType(&[WioI32, WioF32, WioF32], &[WioF32]) // WioTySel
    ts.FuncType(&[WioI32], &[WioF64])                 // WioTyIToF64
    ts.FuncType(&[WioI32], &[WioF32])                 // WioTyIToF32
    ts.FuncType(&[WioF64], &[WioF32])                 // WioTyF64ToF32
    ts.FuncType(&[WioF32], &[WioF64])                 // WioTyF32ToF64
    m.Sec(WioSecType, ts.Done())

    var fns := E2eWasmBin.New(a)
    fns.U32(Trunc[u32](WioCaseCount))
    for i in 0..WioCaseCount {
        fns.B(cases[i].ty)
    }
    m.Sec(WioSecFunction, fns.Done())

    var exps := E2eWasmBin.New(a)
    exps.U32(Trunc[u32](WioCaseCount))
    for i in 0..WioCaseCount {
        exps.Export(cases[i].name, WioExportFunc, Trunc[u32](i))
    }
    m.Sec(WioSecExport, exps.Done())

    var cs := E2eWasmBin.New(a)
    cs.U32(Trunc[u32](WioCaseCount))
    for i in 0..WioCaseCount {
        c := cases[i]
        if c.ty == WioTyII || c.ty == WioTyFFCmp {
            cs.FuncBodyOps(&[0x00], &[WioLocalGet, 0, WioLocalGet, 1, c.op])
        } else if c.ty == WioTySel {
            // select(cond: local 0, true: local 1, false: local 2)
            cs.FuncBodyOps(&[0x00], &[WioLocalGet, 1, WioLocalGet, 2, WioLocalGet, 0, c.op])
        } else {
            cs.FuncBodyOps(&[0x00], &[WioLocalGet, 0, c.op])
        }
    }
    m.Sec(WioSecCode, cs.Done())
    return m.Done()
}

// Instantiates the module into script-lexical `e` and the shared operand arrays. `INTS` holds shift counts 0, 31, 32,
// 33 and -1 plus the int32 extremes (built with `| 0` so they stay int32-tagged); `FLTS` holds signed zeros, values
// equal only after `Math.fround`, the f32 maximum and the first double rounding to f32 infinity, an f32 subnormal
// underflow, NaN, the infinities and 2^24 + 1.
BuildWioSetupJs(a: &Arena, cases: &[WioCaseCount]WioCase): str from a {
    var out := List[u8].New(a)
    AppendUint8ArrayJs(mut out, "__wioBytes", BuildWioWasmBytes(a, cases))
    lines: [5]str = [
        "const wioInst = new WebAssembly.Instance(new WebAssembly.Module(__wioBytes));",
        "const e = wioInst.exports;",
        "const INTS = [0, 1, -1, 7, 31, 32, 33, 0x7fffffff, 0x80000000 | 0, 0x12345678, 0xAAAAAAAA | 0];",
        "const FLTS = [0, -0, 1.5, -2.25, 0.1, 0.10000000000000002, 3.4028234663852886e38, 3.4028235677973366e38, 1e-46, NaN, Infinity, -Infinity, 16777217];",
        "1;",
    ]
    for ln in lines {
        out.Extend(ln.AsBytes()) else {}
        out.Push(0x0A) else {}
    }
    return str.From(out.Done()[..]) else { "" }
}

// One case's script: `run_<name>` calls `e.<name>` from a single call site over every operand pair of its input
// array (`c` is an `INTS` condition for `select`), counting results that differ from the JS reference; the script
// completes with 1 when none did.
BuildWioCaseJs(a: &Arena, c: &WioCase): str from a {
    var out := List[u8].New(a)
    parts: [31]str = [
        "function run_",
        c.name,
        "() { let bad = 0; for (let i = 0; i < ",
        WioItersJs,
        "; i++) { const a = ",
        c.arr,
        "[i % ",
        c.arr,
        ".length]; const b = ",
        c.arr,
        "[((i / ",
        c.arr,
        ".length) | 0) % ",
        c.arr,
        ".length]; const c = INTS[(i * 3 + 1) % INTS.length]; if (!Object.is(e.",
        c.name,
        "(",
        c.args,
        "), ",
        c.want,
        ")) bad++; } return bad; }\nvar bad_",
        c.name,
        " = 0; for (let k = 0; k < ",
        WioRoundsJs,
        "; k++) { bad_",
        c.name,
        " += run_",
        c.name,
        "(); }\nbad_",
        c.name,
        " === 0 ? 1 : 0;\n",
    ]
    for p in parts {
        out.Extend(p.AsBytes()) else {}
    }
    return str.From(out.Done()[..]) else { "" }
}

view struct WioState {
    a: &Arena
    status: int
}

view struct WioEntry {
    a: &Arena
    stage: int
    ok: bool
}

WioEnter(w: mut Inside, st: mut WioEntry) {
    cases := WioCases()
    st.stage = WioStageSetup
    r0 := w.Eval("wio-setup.js", BuildWioSetupJs(st.a, &cases)) else { return }
    if w.TakeException() != word.Undefined || r0 != word.BoxInt32(1) {
        return
    }
    check_inlined := rt.IsJsJitSupported()
    for i in 0..WioCaseCount {
        st.stage = WioStageWrong + i
        before := w.WasmStats() else { return }
        r := w.Eval("wio-case.js", BuildWioCaseJs(st.a, &cases[i])) else { return }
        if w.TakeException() != word.Undefined || r != word.BoxInt32(1) {
            return
        }
        after := w.WasmStats() else { return }
        if check_inlined && after.inlined_sites <= before.inlined_sites {
            st.stage = WioStageNotInlined + i
            return
        }
    }
    st.stage = WioStageHeap
    vf := w.VerifyHeap() else { u32(999) }
    if vf != 0 || w.HeapLost() {
        return
    }
    st.ok = true
}

WioRoot(e: mut Engine, sc: &Scope, st: mut WioState) {
    _ = sc
    before := e.LiveReservations()
    var cl := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.status = 11
        return
    }
    var entry := WioEntry(a: st.a, stage: 0, ok: false)
    leak := cl.Enter(&*e, st.a, none, mut entry, WioEnter) else {
        cl.Close(e)
        st.status = 12
        return
    }
    cl.Close(e)
    if !entry.ok {
        st.status = WioStatusBase + entry.stage
        return
    }
    if vm.CodeRegionCount() != 0 || fault.TrapSiteCount() != 0 ||
        leak.leaked_blocks != 0 || leak.leaked_bytes != 0 || e.LiveReservations() != before {
        st.status = 13
        return
    }
    st.status = 0
}

test "NB-8: every inlinable Wasm leaf op matches its JS reference on edge operands and inlines into Helios O2" (sys: &System) {
    if !rt.IsWasmJitSupported() {
        return
    }
    if sys.args.Len() == 3 && sys.args[2] == WasmInlineOpsSubprocessMode {
        var st := WioState(a: sys.arena, status: 1)
        RunWithHeap[mut WioState](sys.arena, sys.heap, sys.io, TierLiveChildOptions(), mut st, WioRoot) else {
            proc.Exit(2)
        }
        proc.Exit(st.status)
    }
    out := proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], WasmInlineOpsSubprocessMode], b"", 1 << 20) else {
        Assert(false)
        return
    }
    if out.code != 0 {
        sys.Print("NB-8 child failed with exit code {code}\n", (code: out.code)) else {}
    }
    Assert(out.code == 0)
}
