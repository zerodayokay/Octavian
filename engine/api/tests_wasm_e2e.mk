// End-to-end JS <-> Native x86-64 WebAssembly tests through `octavian` (`plan/W1.md`, `L-677`):
//   1. Live native `WebAssembly.Module`/`Instance`, fast JS wrapper, BigInt `i64`, multi-value Array returns,
//      moving Halo nursery GC (`StressGcEveryN | StressVerifyHeap`) inside an imported JS callback while a
//      native Wasm frame is live, JS exception propagation, `WebAssembly.RuntimeError` traps, `memory.grow`
//      + `ArrayBuffer` detachment, mutable `WebAssembly.Global` sync, automatic Liftoff -> Tier-2 tier-up,
//      and zero-leak teardown (`CodeRegionCount == 0`, `TrapSiteCount == 0`).
//   2. `--lockdown` mode: identical JS/Wasm semantics through Tier 0 with zero executable memory (`CodeRegionCount == 0`).

import oct_exec.runtime
import oct_front.wasm
import oct_heap.halo
import oct_heap.word
import oct_jit.rt
import oct_platform.fault
import oct_platform.vm
import std.proc

// ---- Minimal Wasm Binary Encoder for E2E JS Tests ----

struct E2eWasmBin {
    out: List[u8]
}

E2eWasmBin.New(a: &Arena): E2eWasmBin from a {
    return E2eWasmBin(out: List[u8].New(a))
}

E2eWasmBin.B(mut self, v: u8) {
    self.out.Push(v) else {}
}

E2eWasmBin.Bytes(mut self, xs: []u8) {
    self.out.Extend(xs) else {}
}

E2eWasmBin.Ops(mut self, xs: []int) {
    for x in xs {
        self.B(Trunc[u8](x))
    }
}

E2eWasmBin.U32(mut self, val: u32) {
    var v := val
    for {
        var b := Trunc[u8](v & 0x7F)
        v = v >> 7
        if v != 0 {
            b = b | 0x80
        }
        self.B(b)
        if v == 0 {
            break
        }
    }
}

E2eWasmBin.Name(mut self, s: str) {
    bs := s.AsBytes()
    self.U32(Trunc[u32](bs.Len()))
    self.Bytes(bs)
}

E2eWasmBin.Export(mut self, s: str, kind: u8, idx: u32) {
    self.Name(s)
    self.B(kind)
    self.U32(idx)
}

E2eWasmBin.Sec(mut self, id: u8, payload: []u8) {
    self.B(id)
    self.U32(Trunc[u32](payload.Len()))
    self.Bytes(payload)
}

E2eWasmBin.FuncType(mut self, params: []int, results: []int) {
    self.B(0x60)
    self.U32(Trunc[u32](params.Len()))
    self.Ops(params)
    self.U32(Trunc[u32](results.Len()))
    self.Ops(results)
}

E2eWasmBin.FuncBodyOps(mut self, locals: []int, body: []int) {
    total := locals.Len() + body.Len() + 1
    self.U32(Trunc[u32](total))
    self.Ops(locals)
    self.Ops(body)
    self.B(wasm.OpEnd)
}

E2eWasmBin.Done(self): []u8 from self {
    E2eWasmBin(out) := self
    return out.Done()[..]
}

// Encodes the shared E2E Wasm module exercised from real JS:
//   Imports:
//     0: env.gc_add (i32, i32) -> i32
//     1: env.boom () -> ()
//   Memory 0 (1..4 pages, exported "mem")
//   Global 0 (mut i32 = 41, exported "glob")
//   Defined funcs:
//     2: add(a, b) -> a + b
//     3: add64(a, b) -> a + b
//     4: pair(a, b) -> (a + b, a - b)
//     5: call_gc(a, b): mem[0]=a; glob+=1; r=gc_add(a,b); return mem[0]+glob+r
//     6: call_boom(): call boom()
//     7: trap_div(a, b): i32.div_s(a, b)
//     8: grow_and_write(v): memory.grow(1); mem[65536]=v; return memory.size()
//     9: inc_glob(): glob += 10; return glob
BuildE2eWasmBytes(a: &Arena): []u8 from a {
    var m := E2eWasmBin.New(a)
    m.Bytes(wasm.WasmMagic[..])
    m.Bytes(wasm.WasmVersion1[..])

    // Types:
    //   0: (i32, i32) -> i32
    //   1: () -> ()
    //   2: (i64, i64) -> i64
    //   3: (i32, i32) -> (i32, i32)
    //   4: (i32) -> i32
    //   5: () -> i32
    var no_p: [0]int = []
    var ts := E2eWasmBin.New(a)
    ts.U32(6)
    ts.FuncType([0x7F, 0x7F][..], [0x7F][..])
    ts.FuncType(no_p[..], no_p[..])
    ts.FuncType([0x7E, 0x7E][..], [0x7E][..])
    ts.FuncType([0x7F, 0x7F][..], [0x7F, 0x7F][..])
    ts.FuncType([0x7F][..], [0x7F][..])
    ts.FuncType(no_p[..], [0x7F][..])
    m.Sec(1, ts.Done())

    // Imports: env.gc_add (type 0), env.boom (type 1)
    var imps := E2eWasmBin.New(a)
    imps.U32(2)
    imps.Name("env")
    imps.Name("gc_add")
    imps.B(0x00)
    imps.U32(0)
    imps.Name("env")
    imps.Name("boom")
    imps.B(0x00)
    imps.U32(1)
    m.Sec(2, imps.Done())

    // Functions (9 defined: indices 2..10)
    var fns := E2eWasmBin.New(a)
    fns.Ops([9, 0, 2, 3, 0, 1, 0, 4, 5, 4][..])
    m.Sec(3, fns.Done())

    // Memory 0: min 1, max 4
    var mems := E2eWasmBin.New(a)
    mems.Ops([1, 0x01, 1, 4][..])
    m.Sec(5, mems.Done())

    // Global 0: mut i32 = 41
    var globs := E2eWasmBin.New(a)
    globs.Ops([1, 0x7F, 0x01, 0x41, 41, 0x0B][..])
    m.Sec(6, globs.Done())

    // Exports
    var exps := E2eWasmBin.New(a)
    exps.U32(11)
    exps.Export("mem", 0x02, 0)
    exps.Export("glob", 0x03, 0)
    exps.Export("add", 0x00, 2)
    exps.Export("add64", 0x00, 3)
    exps.Export("pair", 0x00, 4)
    exps.Export("call_gc", 0x00, 5)
    exps.Export("call_boom", 0x00, 6)
    exps.Export("trap_div", 0x00, 7)
    exps.Export("grow_and_write", 0x00, 8)
    exps.Export("inc_glob", 0x00, 9)
    exps.Export("read_glob_plus", 0x00, 10)
    m.Sec(7, exps.Done())

    // Code (9 bodies)
    var cs := E2eWasmBin.New(a)
    cs.U32(9)

    // 2: add(a, b) = a + b
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x6A][..])

    // 3: add64(a, b) = a + b
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x7C][..])

    // 4: pair(a, b) = (a + b, a - b)
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x6A, 0x20, 0, 0x20, 1, 0x6B][..])

    // 5: call_gc(a, b):
    //   i32.store (0, a)
    //   global.set 0 (i32.add (global.get 0, 1))
    //   local.set 2 (call 0 (a, b))
    //   return i32.load(0) + global.get 0 + local.get 2
    cs.FuncBodyOps([0x01, 0x01, 0x7F][..], [
        0x41, 0, 0x20, 0, 0x36, 2, 0,
        0x23, 0, 0x41, 1, 0x6A, 0x24, 0,
        0x20, 0, 0x20, 1, 0x10, 0, 0x21, 2,
        0x41, 0, 0x28, 2, 0,
        0x23, 0, 0x6A,
        0x20, 2, 0x6A,
    ][..])

    // 6: call_boom(): call 1
    cs.FuncBodyOps([0x00][..], [0x10, 1][..])

    // 7: trap_div(a, b): i32.div_s(a, b)
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x6D][..])

    // 8: grow_and_write(v):
    //   drop(memory.grow(1))
    //   i32.store (65536 [0x80,0x80,0x04], v)
    //   memory.size
    cs.FuncBodyOps([0x00][..], [
        0x41, 1, 0x40, 0, 0x1A,
        0x41, 0x80, 0x80, 0x04, 0x20, 0, 0x36, 2, 0,
        0x3F, 0,
    ][..])

    // 9: inc_glob(): global.set 0 (global.get 0 + 10); global.get 0
    cs.FuncBodyOps([0x00][..], [0x23, 0, 0x41, 10, 0x6A, 0x24, 0, 0x23, 0][..])

    // 10: read_glob_plus(x): global.get 0 + x (exercises B3 post-valueOf global resync)
    cs.FuncBodyOps([0x00][..], [0x23, 0, 0x20, 0, 0x6A][..])

    m.Sec(10, cs.Done())
    return m.Done()
}

// B1 regression module: externref table + mutable externref global + multi-value `(i32) -> (i32, externref)` import.
BuildB1RefImportBytes(a: &Arena): []u8 from a {
    var m := E2eWasmBin.New(a)
    m.Bytes(wasm.WasmMagic[..])
    m.Bytes(wasm.WasmVersion1[..])

    var ts := E2eWasmBin.New(a)
    ts.U32(1)
    ts.FuncType([0x7F][..], [0x7F, 0x6F][..])
    m.Sec(1, ts.Done())

    var imps := E2eWasmBin.New(a)
    imps.U32(1)
    imps.Name("env")
    imps.Name("make_mv")
    imps.B(0x00)
    imps.U32(0)
    m.Sec(2, imps.Done())

    var fns := E2eWasmBin.New(a)
    fns.Ops([1, 0][..])
    m.Sec(3, fns.Done())

    var tbls := E2eWasmBin.New(a)
    tbls.Ops([1, 0x6F, 0x01, 2, 2][..])
    m.Sec(4, tbls.Done())

    var globs := E2eWasmBin.New(a)
    globs.Ops([1, 0x6F, 0x01, 0xD0, 0x6F, 0x0B][..])
    m.Sec(6, globs.Done())

    var exps := E2eWasmBin.New(a)
    exps.U32(3)
    exps.Export("tbl", 0x01, 0)
    exps.Export("gref", 0x03, 0)
    exps.Export("run", 0x00, 1)
    m.Sec(7, exps.Done())

    var cs := E2eWasmBin.New(a)
    cs.U32(1)
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x10, 0][..])
    m.Sec(10, cs.Done())
    return m.Done()
}

// B2 regression callee (`instB`): own linear memory (mem[0]=700) + own mutable global (gB=50) + export `bumpB(x)`.
BuildB2CalleeBytes(a: &Arena): []u8 from a {
    var m := E2eWasmBin.New(a)
    m.Bytes(wasm.WasmMagic[..])
    m.Bytes(wasm.WasmVersion1[..])

    var ts := E2eWasmBin.New(a)
    ts.U32(1)
    ts.FuncType([0x7F][..], [0x7F][..])
    m.Sec(1, ts.Done())

    var fns := E2eWasmBin.New(a)
    fns.Ops([1, 0][..])
    m.Sec(3, fns.Done())

    var mems := E2eWasmBin.New(a)
    mems.Ops([1, 0x01, 1, 2][..])
    m.Sec(5, mems.Done())

    var globs := E2eWasmBin.New(a)
    globs.Ops([1, 0x7F, 0x01, 0x41, 50, 0x0B][..])
    m.Sec(6, globs.Done())

    var exps := E2eWasmBin.New(a)
    exps.U32(3)
    exps.Export("mem", 0x02, 0)
    exps.Export("gB", 0x03, 0)
    exps.Export("bumpB", 0x00, 0)
    m.Sec(7, exps.Done())

    var cs := E2eWasmBin.New(a)
    cs.U32(1)
    cs.FuncBodyOps([0x00][..], [
        0x41, 0, 0x41, 0, 0x28, 2, 0, 0x20, 0, 0x6A, 0x36, 2, 0,
        0x23, 0, 0x20, 0, 0x6A, 0x24, 0,
        0x41, 0, 0x28, 2, 0, 0x23, 0, 0x6A,
    ][..])
    m.Sec(10, cs.Done())

    // Active data segment: mem[0..4] = 700 (0x000002BC)
    var ds := E2eWasmBin.New(a)
    ds.Ops([1, 0, 0x41, 0, 0x0B, 4, 0xBC, 0x02, 0x00, 0x00][..])
    m.Sec(11, ds.Done())
    return m.Done()
}

// B2 regression caller (`instA`): imports shared `WebAssembly.Table` as table 0 and calls via `call_indirect`.
BuildB2CallerBytes(a: &Arena): []u8 from a {
    var m := E2eWasmBin.New(a)
    m.Bytes(wasm.WasmMagic[..])
    m.Bytes(wasm.WasmVersion1[..])

    var ts := E2eWasmBin.New(a)
    ts.U32(2)
    ts.FuncType([0x7F][..], [0x7F][..])
    ts.FuncType([0x7F, 0x7F][..], [0x7F][..])
    m.Sec(1, ts.Done())

    var imps := E2eWasmBin.New(a)
    imps.U32(1)
    imps.Name("env")
    imps.Name("tbl")
    imps.Ops([0x01, 0x70, 0x00, 2][..])
    m.Sec(2, imps.Done())

    var fns := E2eWasmBin.New(a)
    fns.Ops([1, 1][..])
    m.Sec(3, fns.Done())

    var exps := E2eWasmBin.New(a)
    exps.U32(1)
    exps.Export("dispatch", 0x00, 0)
    m.Sec(7, exps.Done())

    var cs := E2eWasmBin.New(a)
    cs.U32(1)
    cs.FuncBodyOps([0x00][..], [0x20, 1, 0x20, 0, 0x11, 0, 0][..])
    m.Sec(10, cs.Done())
    return m.Done()
}

// Appends `var <name> = new Uint8Array([...]);\n` into `out`.
AppendUint8ArrayJs(out: mut List[u8], name: str, bytes: []u8) {
    out.Extend("var ".AsBytes()) else {}
    out.Extend(name.AsBytes()) else {}
    out.Extend(" = new Uint8Array([".AsBytes()) else {}
    for i in 0..bytes.Len() {
        if i > 0 {
            out.Push(0x2C) else {}
        }
        v := bytes[i]
        if v >= 100 {
            out.Push(0x30 + (v / 100)) else {}
            out.Push(0x30 + ((v / 10) % 10)) else {}
            out.Push(0x30 + (v % 10)) else {}
        } else if v >= 10 {
            out.Push(0x30 + (v / 10)) else {}
            out.Push(0x30 + (v % 10)) else {}
        } else {
            out.Push(0x30 + v) else {}
        }
    }
    out.Extend("]);\n".AsBytes()) else {}
}

// Formats `bytes` as `var __wasmBytes = new Uint8Array([...]);` plus `body_js`.
BuildWasmJsScript(a: &Arena, bytes: []u8, body_js: str): str from a {
    var out := List[u8].New(a)
    AppendUint8ArrayJs(mut out, "__wasmBytes", bytes)
    out.Extend(body_js.AsBytes()) else {}
    return str.From(out.Done()[..]) else { "" }
}

const E2eWasmSetupAndCoreJs: str = "var __gcAllocSink = null; var __mod = new WebAssembly.Module(__wasmBytes); var __inst = new WebAssembly.Instance(__mod, { env: { gc_add: function(a, b) { var arr = []; for (var i = 0; i < 600; i++) { arr.push({ idx: i, sum: a + b + i }); } __gcAllocSink = arr[599]; return (a + b + 1) | 0; }, boom: function() { throw new Error('from-js'); } } }); var __ex = __inst.exports; var __acc = 0; for (var k = 0; k < 30; k++) { __acc = (__acc + __ex.add(k, 7)) | 0; } var __b64 = __ex.add64(1000000000000n, 234567890123n); var __pr = __ex.pair(50, 8); var __boomMsg = ''; try { __ex.call_boom(); } catch (e) { __boomMsg = e && e.message ? e.message : ''; } var __trapOk = false; try { __ex.trap_div(1, 0); } catch (e) { __trapOk = (e instanceof WebAssembly.RuntimeError); } var __oldBuf = __ex.mem.buffer; var __pages = __ex.grow_and_write(0x1234567); var __detachedOk = (__oldBuf.byteLength === 0); var __grownVal = new Int32Array(__ex.mem.buffer)[16384]; var __g0 = __ex.glob.value; __ex.glob.value = 100; var __g1 = __ex.inc_glob(); var __g2 = __ex.glob.value; __ex.glob.value = 41; (__acc === (29 * 30 / 2 + 30 * 7) && __b64 === 1234567890123n && Array.isArray(__pr) && __pr.length === 2 && __pr[0] === 58 && __pr[1] === 42 && __boomMsg === 'from-js' && __trapOk === true && __pages === 2 && __detachedOk === true && __grownVal === 0x1234567 && __g0 === 41 && __g1 === 110 && __g2 === 110) ? 1 : 0;"

const E2eWasmGcCallJs: str = "var __gcRes = __ex.call_gc(10, 20); var __mem0 = new Int32Array(__ex.mem.buffer)[0]; var __gAfter = __ex.glob.value; (__gcRes === (10 + 42 + 31) && __mem0 === 10 && __gAfter === 42 && __gcAllocSink && __gcAllocSink.sum === 629) ? 1 : 0;"

const E2eWasmB1RegJs: str = "var __b1Inst = null; var __b1Mod = new WebAssembly.Module(__b1Bytes); __b1Inst = new WebAssembly.Instance(__b1Mod, { env: { make_mv: function(x) { var pad = []; for (var j = 0; j < 40; j++) { pad.push({ k: j, v: x + j }); } __b1Inst.exports.tbl.set(0, { t: x, hold: pad[39] }); __b1Inst.exports.gref.value = { g: x, ref: pad[0] }; return [x + 1, { tag: 'b1-live', n: x }]; } } }); var __b1Ok = true; for (var i = 0; i < 25; i++) { var out = __b1Inst.exports.run(i); if (!Array.isArray(out) || out.length !== 2 || out[0] !== i + 1 || !out[1] || out[1].tag !== 'b1-live' || out[1].n !== i) { __b1Ok = false; break; } } var __t0 = __b1Inst.exports.tbl.get(0); var __gr = __b1Inst.exports.gref.value; (__b1Ok && __t0 && __t0.t === 24 && __gr && __gr.g === 24) ? 1 : 0;"

const E2eWasmB2RegJs: str = "var __sharedTbl = new WebAssembly.Table({ initial: 2, element: 'anyfunc' }); var __instB = new WebAssembly.Instance(new WebAssembly.Module(__b2CalleeBytes)); var __instA = new WebAssembly.Instance(new WebAssembly.Module(__b2CallerBytes), { env: { tbl: __sharedTbl } }); __sharedTbl.set(0, __instB.exports.bumpB); var __r1 = __instA.exports.dispatch(0, 7); var __r2 = __instA.exports.dispatch(0, 7); var __memB = new Int32Array(__instB.exports.mem.buffer)[0]; var __gB = __instB.exports.gB.value; (__r1 === 764 && __r2 === 778 && __memB === 714 && __gB === 64) ? 1 : 0;"

const E2eWasmB3RegJs: str = "var __b3Mod = new WebAssembly.Module(__wasmBytes); var __b3Inst = new WebAssembly.Instance(__b3Mod, { env: { gc_add: function(a, b) { return (a + b) | 0; }, boom: function() {} } }); var __b3Ex = __b3Inst.exports; var __b3Res = __b3Ex.read_glob_plus({ valueOf: function() { __b3Ex.glob.value = 99; __b3Ex.inc_glob(); return 5; } }); (__b3Res === 114 && __b3Ex.glob.value === 109) ? 1 : 0;"

// W1K module 1: imports `env.mem` `(memory 1)` and exports `load32`, `store32`, `size`, `grow`, `fill`, `copy`.
BuildW1kImportMemBytes(a: &Arena): []u8 from a {
    var m := E2eWasmBin.New(a)
    m.Bytes(wasm.WasmMagic[..])
    m.Bytes(wasm.WasmVersion1[..])

    var no_p: [0]int = []
    var ts := E2eWasmBin.New(a)
    ts.U32(4)
    ts.FuncType([0x7F][..], [0x7F][..])
    ts.FuncType([0x7F, 0x7F][..], no_p[..])
    ts.FuncType(no_p[..], [0x7F][..])
    ts.FuncType([0x7F, 0x7F, 0x7F][..], no_p[..])
    m.Sec(1, ts.Done())

    // Import env.mem : memory min=1 (no max, compatible with both unshared 1..4 and shared 1..2).
    var imps := E2eWasmBin.New(a)
    imps.U32(1)
    imps.Name("env")
    imps.Name("mem")
    imps.Ops([0x02, 0x00, 1][..])
    m.Sec(2, imps.Done())

    // 6 defined funcs: load32(0), store32(1), size(2), grow(3), fill(4), copy(5)
    var fns := E2eWasmBin.New(a)
    fns.Ops([6, 0, 1, 2, 0, 3, 3][..])
    m.Sec(3, fns.Done())

    var exps := E2eWasmBin.New(a)
    exps.U32(6)
    exps.Export("load32", 0x00, 0)
    exps.Export("store32", 0x00, 1)
    exps.Export("size", 0x00, 2)
    exps.Export("grow", 0x00, 3)
    exps.Export("fill", 0x00, 4)
    exps.Export("copy", 0x00, 5)
    m.Sec(7, exps.Done())

    var cs := E2eWasmBin.New(a)
    cs.U32(6)
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x28, 2, 0][..])
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x36, 2, 0][..])
    cs.FuncBodyOps([0x00][..], [0x3F, 0][..])
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x40, 0][..])
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x20, 2, 0xFC, 11, 0][..])
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x20, 2, 0xFC, 10, 0, 0][..])
    m.Sec(10, cs.Done())
    return m.Done()
}

// W1K module 2: pure compute module (0 memories, 0 tables, 0 globals, 0 imports) exporting `add(a, b)` & `div_s(a, b)`.
BuildW1kPureAddBytes(a: &Arena): []u8 from a {
    var m := E2eWasmBin.New(a)
    m.Bytes(wasm.WasmMagic[..])
    m.Bytes(wasm.WasmVersion1[..])

    var ts := E2eWasmBin.New(a)
    ts.U32(1)
    ts.FuncType([0x7F, 0x7F][..], [0x7F][..])
    m.Sec(1, ts.Done())

    var fns := E2eWasmBin.New(a)
    fns.Ops([2, 0, 0][..])
    m.Sec(3, fns.Done())

    var exps := E2eWasmBin.New(a)
    exps.U32(2)
    exps.Export("add", 0x00, 0)
    exps.Export("div_s", 0x00, 1)
    m.Sec(7, exps.Done())

    var cs := E2eWasmBin.New(a)
    cs.U32(2)
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x6A][..])
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x6D][..])
    m.Sec(10, cs.Done())
    return m.Done()
}

const E2eW1kGuardedJs: str = "var __gMem = new WebAssembly.Memory({ initial: 1, maximum: 4 }); var __gMod = new WebAssembly.Module(__w1kMemBytes); var __gInst = new WebAssembly.Instance(__gMod, { env: { mem: __gMem } }); var __gEx = __gInst.exports; var __u8 = new Uint8Array(__gMem.buffer); __u8[0] = 0x78; __u8[1] = 0x56; __u8[2] = 0x34; __u8[3] = 0x12; var __r0 = __gEx.load32(0); __gEx.store32(65532, 0x0CAFEBAB); var __tailOk = (__u8[65532] === 0xAB && __u8[65533] === 0xEB && __u8[65534] === 0xAF && __u8[65535] === 0x0C); var __t1OobLd = false; try { __gEx.load32(65536); } catch (e) { __t1OobLd = (e instanceof WebAssembly.RuntimeError); } var __t1OobSt = false; try { __gEx.store32(1000000, 42); } catch (e) { __t1OobSt = (e instanceof WebAssembly.RuntimeError); } var __afterTrap = __gEx.load32(65532); var __oldBuf = __gMem.buffer; var __oldPages = __gMem.grow(1); var __detOk = (__oldBuf.byteLength === 0 && __oldBuf.detached === true && __gMem.buffer.byteLength === 131072 && __gEx.size() === 2); var __presOk = (__gEx.load32(0) === 0x12345678 && __gEx.load32(65532) === 0x0CAFEBAB); __gEx.store32(65536, 0x11223344); var __gPage1 = __gEx.load32(65536); __gEx.fill(1024, 0x5A, 16); __gEx.copy(65600, 1024, 16); var __bulkOk = (new Uint8Array(__gMem.buffer)[65615] === 0x5A); var __warm = 0; for (var i = 0; i < 120; i++) { __warm = __gEx.load32(0); } var __t2OobLd = false; try { __gEx.load32(131072); } catch (e) { __t2OobLd = (e instanceof WebAssembly.RuntimeError); } var __t2OobSt = false; try { __gEx.store32(2000000, 99); } catch (e) { __t2OobSt = (e instanceof WebAssembly.RuntimeError); } (__r0 === 0x12345678 && __tailOk && __t1OobLd && __t1OobSt && __afterTrap === 0x0CAFEBAB && __oldPages === 1 && __detOk && __presOk && __gPage1 === 0x11223344 && __bulkOk && __warm === 0x12345678 && __t2OobLd && __t2OobSt) ? 1 : 0;"

const E2eW1kSharedAndCapJs: str = "var __sMem = new WebAssembly.Memory({ initial: 1, maximum: 2, shared: true }); var __sInst = new WebAssembly.Instance(__gMod, { env: { mem: __sMem } }); var __sEx = __sInst.exports; var __sI32 = new Int32Array(__sMem.buffer); __sI32[0] = 0x2468ACE; var __sR0 = __sEx.load32(0); __sEx.store32(65532, 0x13579BD); var __sTail = __sI32[16383]; var __sOobLd = false; try { __sEx.load32(65536); } catch (e) { __sOobLd = (e instanceof WebAssembly.RuntimeError); } var __sOobSt = false; try { __sEx.store32(1000000, 7); } catch (e) { __sOobSt = (e instanceof WebAssembly.RuntimeError); } var __sOld = __sMem.grow(1); __sEx.store32(65536, 777); var __sP1 = __sEx.load32(65536); var __sOob2 = false; try { __sEx.load32(131072); } catch (e) { __sOob2 = (e instanceof WebAssembly.RuntimeError); } var __extras = []; for (var k = 0; k < 17; k++) { __extras.push(new WebAssembly.Memory({ initial: 1, maximum: 2 })); } var __fbMem = __extras[16]; var __fbInst = new WebAssembly.Instance(__gMod, { env: { mem: __fbMem } }); __fbInst.exports.store32(0, 555); var __fbOob = false; try { __fbInst.exports.load32(65536); } catch (e) { __fbOob = (e instanceof WebAssembly.RuntimeError); } (__sMem.buffer instanceof SharedArrayBuffer && __sR0 === 0x2468ACE && __sTail === 0x13579BD && __sOobLd && __sOobSt && __sOld === 1 && __sEx.size() === 2 && __sP1 === 777 && __sOob2 && __fbInst.exports.load32(0) === 555 && __fbOob) ? 1 : 0;"

const E2eW1kPureSetupJs: str = "var __pMod = new WebAssembly.Module(__w1kPureBytes); var __pInst = new WebAssembly.Instance(__pMod); var __pAdd = __pInst.exports.add; var __pDiv = __pInst.exports.div_s; var __pWarm = __pAdd(3, 4); var __pTrap = false; try { __pDiv(10, 0); } catch (e) { __pTrap = (e instanceof WebAssembly.RuntimeError); } var __pCoerce = __pAdd('5', { valueOf: function() { return 6; } }); (__pWarm === 7 && __pTrap && __pCoerce === 11) ? 1 : 0;"

// Pure-scalar Wasm module covering 0..4 args (`i32`/`f32`/`f64`), void return, and `div_s` trap (`W1L`).
BuildW1lMultiArityBytes(a: &Arena): []u8 from a {
    var m := E2eWasmBin.New(a)
    m.Bytes(wasm.WasmMagic[..])
    m.Bytes(wasm.WasmVersion1[..])

    var ts := E2eWasmBin.New(a)
    ts.U32(7)
    var no_p: [0]int = []
    var no_r: [0]int = []
    ts.FuncType(no_p[..], [0x7F][..])                     // 0: () -> i32
    ts.FuncType([0x7F][..], [0x7F][..])                   // 1: (i32) -> i32
    ts.FuncType([0x7F, 0x7F][..], [0x7F][..])             // 2: (i32, i32) -> i32
    ts.FuncType([0x7F, 0x7C, 0x7F][..], [0x7C][..])       // 3: (i32, f64, i32) -> f64
    ts.FuncType([0x7F, 0x7F, 0x7F, 0x7F][..], [0x7F][..]) // 4: (i32, i32, i32, i32) -> i32
    ts.FuncType([0x7D, 0x7D][..], [0x7D][..])             // 5: (f32, f32) -> f32
    ts.FuncType(no_p[..], no_r[..])                       // 6: () -> ()
    m.Sec(1, ts.Done())

    var fns := E2eWasmBin.New(a)
    fns.Ops([8, 0, 1, 2, 3, 4, 5, 6, 2][..])
    m.Sec(3, fns.Done())

    var exps := E2eWasmBin.New(a)
    exps.U32(8)
    exps.Export("c42", 0x00, 0)
    exps.Export("inc", 0x00, 1)
    exps.Export("add", 0x00, 2)
    exps.Export("f3", 0x00, 3)
    exps.Export("f4", 0x00, 4)
    exps.Export("f32_add", 0x00, 5)
    exps.Export("nop_fn", 0x00, 6)
    exps.Export("div_s", 0x00, 7)
    m.Sec(7, exps.Done())

    var cs := E2eWasmBin.New(a)
    cs.U32(8)
    cs.FuncBodyOps([0x00][..], [0x41, 42][..])
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x41, 1, 0x6A][..])
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x6A][..])
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0xB7, 0x20, 1, 0xA0, 0x20, 2, 0xB7, 0xA0][..])
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x6A, 0x20, 2, 0x6A, 0x20, 3, 0x6A][..])
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x92][..])
    cs.FuncBodyOps([0x00][..], no_p[..])
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x6D][..])
    m.Sec(10, cs.Done())
    return m.Done()
}

const E2eW1lSetupJs: str = "var __lMod = new WebAssembly.Module(__w1lBytes); var __lInst = new WebAssembly.Instance(__lMod); var __lEx = __lInst.exports; function __lHotMethod(e, n) { var s = 0; for (var i = 0; i < n; i++) s = (s + e.add(i, 7)) | 0; return s; } function __lHotDirect(f, n) { var s = 0; for (var i = 0; i < n; i++) s = (s + f(i, 7)) | 0; return s; } function __lHotArities(e, n) { var s0 = 0, s1 = 0, s3 = 0.0, s4 = 0, uOk = true; for (var i = 0; i < n; i++) { s0 = (s0 + e.c42()) | 0; s1 = (s1 + e.inc(i)) | 0; s3 = s3 + e.f3(i, 1.5, 2); s4 = (s4 + e.f4(i, 1, 2, 3)) | 0; if (e.nop_fn() !== undefined) uOk = false; } var f32a = e.f32_add(1.25, 2.5); var f32n = e.f32_add(NaN, 1.0); var extraSide = 0; var extraObj = { valueOf: function() { extraSide++; return 99; } }; var extraR = e.add(3, 4, extraObj); var missR = e.add(5); return (s0 === 168000 && s1 === 8002000 && s3 === 8012000 && s4 === 8022000 && uOk && f32a === 3.75 && Number.isNaN(f32n) && extraSide === 0 && extraR === 7 && missR === 5) ? 1 : 0; } function __lPolyCall(fn, a, b) { return fn(a, b); } function __lHotDiv(e, a, b) { return e.div_s(a, b); } function __lMakeFake(inst, idx) { return { m(a, b) { return inst ? (a - b + idx + 100) : -1; } }.m; } __lHotMethod(__lEx, 5000); __lHotDirect(__lEx.add, 5000); 1;"

const E2eW1lPolyCoerceTrapJs: str = "var __d50 = __lHotDirect(__lEx.add, 50000); var __arOk = __lHotArities(__lEx, 4000); var __pSum = 0; for (var i = 0; i < 5000; i++) __pSum = (__pSum + __lPolyCall(__lEx.add, i, 1)) | 0; var __jsRes = __lPolyCall(function(a, b) { return a * b + 1; }, 4, 5); var __fakeFn = __lMakeFake(__lInst, 0); var __fakeRes = __lPolyCall(__fakeFn, 10, 3); var __altWasm = __lPolyCall(__lEx.div_s, 20, 4); var __nonCallErr = false; try { __lPolyCall(42, 1, 2); } catch (e) { __nonCallErr = (e instanceof TypeError); } var __side = 0; var __vObj = { valueOf: function() { __side++; return 5; } }; var __c1 = __lPolyCall(__lEx.add, __vObj, '6'); var __c2 = __lPolyCall(__lEx.add, 42.9, 2147483648.0); var __divWarm = 0; for (var j = 0; j < 5000; j++) __divWarm = __lHotDiv(__lEx, 20, 4); var __trapOk = false; try { __lHotDiv(__lEx, 10, 0); } catch (e) { __trapOk = (e instanceof WebAssembly.RuntimeError); } var __divAfter = __lHotDiv(__lEx, 25, 5); (__d50 === 1250325000 && __arOk === 1 && __pSum === 12502500 && __jsRes === 21 && __fakeRes === 107 && __altWasm === 5 && __nonCallErr && __side === 1 && __c1 === 11 && __c2 === -2147483606 && __divWarm === 5 && __trapOk && __divAfter === 5) ? 1 : 0;"

// ---- Subprocess Harness ----

const WasmE2eLiveMode: str = "w1i-e2e-live"
const WasmE2eLockdownMode: str = "w1i-e2e-lockdown"
const WasmE2eRegMode: str = "w1i-e2e-regressions"
const WasmE2eW1kMode: str = "w1k-e2e-guarded-fast"
const WasmE2eW1lMode: str = "w1l-e2e-helios-direct"

enum WasmE2eKind: u8 {
    Live
    Lockdown
    Regressions
    W1kGuardedAndFast
    W1lHeliosDirect
}

view struct WasmE2eState {
    a: &Arena
    kind: WasmE2eKind
    status: int
}

view struct WasmE2eEntry {
    a: &Arena
    kind: WasmE2eKind
    stage: int
    ok: bool
}

WasmE2eRunRegressions(w: mut Inside, st: mut WasmE2eEntry) {
    // B1: moving Halo GC on freshly returned JS multi-value Array during post-import `JsInternRef` resync!
    st.stage = 41
    var s1_out := List[u8].New(st.a)
    AppendUint8ArrayJs(mut s1_out, "__b1Bytes", BuildB1RefImportBytes(st.a))
    s1_out.Extend(E2eWasmB1RegJs.AsBytes()) else {}
    s1_js := str.From(s1_out.Done()[..]) else { "" }
    w.env.s.agent_cx.stress = halo.StressGcEveryN | halo.StressEvacuateAll | halo.StressVerifyHeap
    col0 := runtime.CollectionCount(&w.env)
    r_b1 := w.Eval("w1i-b1.js", s1_js) else err {
        w.env.s.agent_cx.stress = halo.StressVerifyHeap
        _ = err
        if w.HeapLost() {
            st.stage = 47
        } else {
            st.stage = 48
        }
        return
    }
    col1 := runtime.CollectionCount(&w.env)
    w.env.s.agent_cx.stress = halo.StressVerifyHeap
    if w.TakeException() != word.Undefined {
        st.stage = 44
        return
    }
    if r_b1 != word.BoxInt32(1) {
        st.stage = 45
        return
    }
    if col1 <= col0 {
        st.stage = 46
        return
    }

    // B2: cross-instance `call_indirect` over shared `WebAssembly.Table` reading/mutating foreign memory & global!
    st.stage = 42
    var s2_out := List[u8].New(st.a)
    AppendUint8ArrayJs(mut s2_out, "__b2CalleeBytes", BuildB2CalleeBytes(st.a))
    AppendUint8ArrayJs(mut s2_out, "__b2CallerBytes", BuildB2CallerBytes(st.a))
    s2_out.Extend(E2eWasmB2RegJs.AsBytes()) else {}
    s2_js := str.From(s2_out.Done()[..]) else { "" }
    r_b2 := w.Eval("w1i-b2.js", s2_js) else { return }
    if w.TakeException() != word.Undefined || r_b2 != word.BoxInt32(1) {
        return
    }

    // B3: `valueOf()` JS argument coercion mutating globals & re-entering Wasm before outer call runs!
    st.stage = 43
    s3_js := BuildWasmJsScript(st.a, BuildE2eWasmBytes(st.a), E2eWasmB3RegJs)
    r_b3 := w.Eval("w1i-b3.js", s3_js) else { return }
    if w.TakeException() != word.Undefined || r_b3 != word.BoxInt32(1) {
        return
    }
    st.ok = !w.HeapLost()
}

WasmE2eRunW1k(w: mut Inside, st: mut WasmE2eEntry) {
    // Stage 61: Guarded 10 GiB JS WebAssembly.Memory, real hardware VEH/SIGSEGV OOB trap (Tier 1 & Tier 2), in-place grow + detach.
    st.stage = 61
    var s1_out := List[u8].New(st.a)
    AppendUint8ArrayJs(mut s1_out, "__w1kMemBytes", BuildW1kImportMemBytes(st.a))
    s1_out.Extend(E2eW1kGuardedJs.AsBytes()) else {}
    s1_js := str.From(s1_out.Done()[..]) else { "" }
    r1 := w.Eval("w1k-guarded.js", s1_js) else { return }
    if w.TakeException() != word.Undefined || r1 != word.BoxInt32(1) {
        return
    }
    st.stage = 62
    ws1 := w.WasmStats() else { return }
    if ws1.guarded_memories < 1 || ws1.trap_sites_registered == 0 || fault.TrapSiteCount() == 0 || ws1.tier_up_count < 1 {
        return
    }

    // Verify non-ref stateful `load32` allocates 0 bytes in Halo nursery across 1,000 calls!
    st.stage = 63
    g_load := w.Eval("w1k-get-load.js", "__gEx.load32") else { return }
    if !word.IsObject(g_load) || w.TakeException() != word.Undefined {
        return
    }
    gt := runtime.ReserveTopWith(mut w.env, [g_load][..]) else { return }
    defer runtime.Release(mut w.env, gt)
    top_s0 := w.env.s.nursery.OpenTop(&*w.env.s.agent_cx)
    blk_s0 := w.env.s.nursery.OpenBlock()
    col_s0 := runtime.CollectionCount(&w.env)
    for _ in 0..1000 {
        lv := runtime.Call(mut w.env, gt.Load(&*w.env.vs, 0), word.Undefined, [word.BoxInt32(0)][..])
        if lv != word.BoxInt32(0x1234_5678) {
            return
        }
    }
    if w.env.s.nursery.OpenTop(&*w.env.s.agent_cx) != top_s0 ||
        w.env.s.nursery.OpenBlock() != blk_s0 ||
        runtime.CollectionCount(&w.env) != col_s0 {
        st.stage = 64
        return
    }

    // Stage 65: Shared WebAssembly.Memory (SAB) & >16-cap fallback safely compile/run explicit bounds checks (never guarded on SAB!).
    st.stage = 65
    r2 := w.Eval("w1k-shared-cap.js", E2eW1kSharedAndCapJs) else { return }
    if w.TakeException() != word.Undefined || r2 != word.BoxInt32(1) {
        return
    }

    // Stage 66: Pure fast export `add(a, b)` executes with 0 GC allocations across 10,000 calls + `LiveWasmLookupFastTarget`!
    st.stage = 66
    var s3_out := List[u8].New(st.a)
    AppendUint8ArrayJs(mut s3_out, "__w1kPureBytes", BuildW1kPureAddBytes(st.a))
    s3_out.Extend(E2eW1kPureSetupJs.AsBytes()) else {}
    s3_js := str.From(s3_out.Done()[..]) else { "" }
    r3 := w.Eval("w1k-pure-setup.js", s3_js) else { return }
    if w.TakeException() != word.Undefined || r3 != word.BoxInt32(1) {
        return
    }
    p_add := w.Eval("w1k-get-add.js", "__pAdd") else { return }
    if !word.IsObject(p_add) || w.TakeException() != word.Undefined {
        return
    }
    st.stage = 67
    ft := rt.LiveWasmLookupFastTarget(&w.env, p_add, 2) else { return }
    if !ft.is_pure || ft.ctx_addr == 0 || ft.fast_pc == 0 || ft.target_pc == 0 || ft.fn_index != 0 {
        return
    }
    if rt.LiveWasmLookupFastTarget(&w.env, p_add, 3).IsSome() {
        return
    }
    pt := runtime.ReserveTopWith(mut w.env, [p_add][..]) else { return }
    defer runtime.Release(mut w.env, pt)
    top_p0 := w.env.s.nursery.OpenTop(&*w.env.s.agent_cx)
    blk_p0 := w.env.s.nursery.OpenBlock()
    col_p0 := runtime.CollectionCount(&w.env)
    var acc: i32 = 0
    for i in 0..10_000 {
        rv := runtime.Call(mut w.env, pt.Load(&*w.env.vs, 0), word.Undefined, [word.BoxInt32(Trunc[i32](i)), word.BoxInt32(7)][..])
        if !word.IsInt32(rv) {
            st.stage = 68
            return
        }
        acc = acc +% word.UnboxInt32(rv)
    }
    if acc != 50_065_000 {
        st.stage = 69
        return
    }
    if w.env.s.nursery.OpenTop(&*w.env.s.agent_cx) != top_p0 ||
        w.env.s.nursery.OpenBlock() != blk_p0 ||
        runtime.CollectionCount(&w.env) != col_p0 {
        st.stage = 70
        return
    }
    st.ok = !w.HeapLost()
}

WasmE2eRunW1l(w: mut Inside, st: mut WasmE2eEntry) {
    // Stage 81: Setup pure multi-arity Wasm module and warm Helios JS O2 callers (`__lHotMethod`, `__lHotDirect`).
    st.stage = 81
    var s1_out := List[u8].New(st.a)
    AppendUint8ArrayJs(mut s1_out, "__w1lBytes", BuildW1lMultiArityBytes(st.a))
    s1_out.Extend(E2eW1lSetupJs.AsBytes()) else {}
    s1_js := str.From(s1_out.Done()[..]) else { "" }
    r1 := w.Eval("w1l-setup.js", s1_js) else { return }
    if w.TakeException() != word.Undefined || r1 != word.BoxInt32(1) {
        return
    }

    // Stage 82: Steady-state 100,000-call hot Helios JS O2 `e.add(i, 7)` loop -> exact sum, 0 GC allocations,
    // `helios_fns >= 1`, `helios_entries >= 1`, and `fast_wrapper_calls` incremented by >= 100,000!
    st.stage = 82
    fn_hot := w.Eval("w1l-get-fn.js", "__lHotMethod") else { return }
    ex_obj := w.Eval("w1l-get-ex.js", "__lEx") else { return }
    if !word.IsObject(fn_hot) || !word.IsObject(ex_obj) || w.TakeException() != word.Undefined {
        return
    }
    rt_top := runtime.ReserveTopWith(mut w.env, [fn_hot, ex_obj][..]) else { return }
    defer runtime.Release(mut w.env, rt_top)

    // One more warm call to guarantee function-entry Helios JS O2 is installed before measuring 0-alloc steady state.
    _ = runtime.Call(mut w.env, rt_top.Load(&*w.env.vs, 0), word.Undefined, [rt_top.Load(&*w.env.vs, 1), word.BoxInt32(2000)][..])
    if w.TakeException() != word.Undefined {
        st.stage = 83
        return
    }
    ts0 := w.TierStats() else { return }
    ws0 := w.WasmStats() else { return }
    top0 := w.env.s.nursery.OpenTop(&*w.env.s.agent_cx)
    blk0 := w.env.s.nursery.OpenBlock()
    col0 := runtime.CollectionCount(&w.env)

    rv := runtime.Call(mut w.env, rt_top.Load(&*w.env.vs, 0), word.Undefined, [rt_top.Load(&*w.env.vs, 1), word.BoxInt32(100_000)][..])
    if w.TakeException() != word.Undefined || rv != word.BoxInt32(705_682_704) {
        st.stage = 84
        return
    }
    if w.env.s.nursery.OpenTop(&*w.env.s.agent_cx) != top0 ||
        w.env.s.nursery.OpenBlock() != blk0 ||
        runtime.CollectionCount(&w.env) != col0 {
        st.stage = 85
        return
    }
    ts1 := w.TierStats() else { return }
    ws1 := w.WasmStats() else { return }
    if Target.os == Os.Windows && Target.arch == Arch.X64 {
        if ts1.helios_fns < 1 || ts1.helios_entries <= ts0.helios_entries {
            st.stage = 86
            return
        }
    }
    if ws1.fast_wrapper_calls < ws0.fast_wrapper_calls +% 100_000 || ws1.tier_up_count < 1 {
        st.stage = 87
        return
    }

    // Stage 88: Direct `f(i, 7)`, 0/1/3/4 args (`i32`/`f32`/`f64`/void/NaN), extra & missing args,
    // polymorphic fallback (JS fn, spoofed 2-capture method closure, second Wasm export, non-callable TypeError),
    // WebIDL coercion (`valueOf`, string, float -> i32), and Wasm `div_s` trap caught by JS `try/catch`!
    st.stage = 88
    r2 := w.Eval("w1l-poly-coerce-trap.js", E2eW1lPolyCoerceTrapJs) else { return }
    if w.TakeException() != word.Undefined || r2 != word.BoxInt32(1) {
        return
    }
    st.ok = !w.HeapLost()
}

WasmE2eEnter(w: mut Inside, st: mut WasmE2eEntry) {
    if st.kind == WasmE2eKind.Regressions {
        WasmE2eRunRegressions(w, st)
        return
    }
    if st.kind == WasmE2eKind.W1kGuardedAndFast {
        WasmE2eRunW1k(w, st)
        return
    }
    if st.kind == WasmE2eKind.W1lHeliosDirect {
        WasmE2eRunW1l(w, st)
        return
    }
    bytes := BuildE2eWasmBytes(st.a)
    setup_js := BuildWasmJsScript(st.a, bytes, E2eWasmSetupAndCoreJs)

    if st.kind == WasmE2eKind.Live {
        st.stage = 1
        if !WasmSetTierUpBudget(&w.env, 8) {
            return
        }
        st.stage = 2
        r1 := w.Eval("w1i-e2e.js", setup_js) else { return }
        if r1 != word.BoxInt32(1) || w.TakeException() != word.Undefined {
            return
        }
        st.stage = 31
        // Enable aggressive moving nursery GC + evacuate-all + HV1 verification while native Wasm calls back into JS!
        w.env.s.agent_cx.stress = halo.StressGcEveryN | halo.StressEvacuateAll | halo.StressVerifyHeap
        col0 := runtime.CollectionCount(&w.env)
        r2 := w.Eval("w1i-e2e-gc.js", E2eWasmGcCallJs) else { return }
        col1 := runtime.CollectionCount(&w.env)
        w.env.s.agent_cx.stress = halo.StressVerifyHeap
        if w.TakeException() != word.Undefined {
            st.stage = 32
            return
        }
        if r2 != word.BoxInt32(1) {
            st.stage = 33
            return
        }
        if col1 <= col0 {
            st.stage = 34
            return
        }
        st.stage = 4
        ws := w.WasmStats() else { return }
        if ws.modules_compiled < 1 || ws.native_calls < 30 || ws.fast_wrapper_calls < 20 || ws.tier_up_count < 1 {
            return
        }
        st.ok = !w.HeapLost()
        return
    }

    // Lockdown mode: verify zero executable memory and identical JS/Wasm semantics on Tier 0!
    st.stage = 10
    if w.WasmStats().IsSome() || vm.CodeRegionCount() != 0 {
        return
    }
    st.stage = 11
    r1 := w.Eval("w1i-lockdown.js", setup_js) else { return }
    if r1 != word.BoxInt32(1) || w.TakeException() != word.Undefined || vm.CodeRegionCount() != 0 {
        return
    }
    st.stage = 12
    r2 := w.Eval("w1i-lockdown-gc.js", E2eWasmGcCallJs) else { return }
    if r2 != word.BoxInt32(1) || w.TakeException() != word.Undefined || vm.CodeRegionCount() != 0 {
        return
    }
    st.ok = !w.HeapLost()
}

WasmE2eRoot(e: mut Engine, sc: &Scope, st: mut WasmE2eState) {
    _ = sc
    before := e.LiveReservations()
    is_lockdown := st.kind == WasmE2eKind.Lockdown
    var copts := ClusterOptions.Default()
    copts.lockdown = is_lockdown
    if st.kind == WasmE2eKind.W1kGuardedAndFast {
        copts.shared_memory = true
    }
    var cl := e.NewCluster(st.a, copts) else {
        st.status = 11
        return
    }
    if cl.Lockdown() != is_lockdown {
        cl.Close(e)
        st.status = 12
        return
    }
    var entry := WasmE2eEntry(a: st.a, kind: st.kind, stage: 0, ok: false)
    leak := cl.Enter(&*e, st.a, none, mut entry, WasmE2eEnter) else {
        cl.Close(e)
        st.status = 13
        return
    }
    cl.Close(e)
    if !entry.ok {
        st.status = 20 + entry.stage
        return
    }
    if vm.CodeRegionCount() != 0 || fault.TrapSiteCount() != 0 {
        st.status = 14
        return
    }
    if leak.leaked_blocks != 0 || leak.leaked_bytes != 0 || e.LiveReservations() != before {
        st.status = 15
        return
    }
    st.status = 0
}

RunWasmE2eSubprocess(sys: &System, mode: str, kind: WasmE2eKind): bool {
    if kind != WasmE2eKind.Lockdown && !rt.IsWasmJitSupported() {
        return true
    }
    if sys.args.Len() == 3 && sys.args[2] == mode {
        var st := WasmE2eState(a: sys.arena, kind: kind, status: 1)
        RunWithHeap[mut WasmE2eState](sys.arena, sys.heap, sys.io, TierLiveChildOptions(), mut st, WasmE2eRoot) else {
            proc.Exit(2)
        }
        proc.Exit(st.status)
    }
    out := proc.Run(sys.arena, sys.io, [sys.args[0], sys.args[1], mode][..], b"", 1 << 20) else {
        return false
    }
    if out.code != 0 {
        sys.Print("W1I E2E child {mode} failed with exit code {code}\n", (mode: mode, code: out.code)) else {}
    }
    return out.code == 0
}

test "W1I E2E: live native JS WebAssembly.Instance, fast wrapper, moving Halo GC, memory.grow, traps & tier-up" (sys: &System) {
    Assert(RunWasmE2eSubprocess(sys, WasmE2eLiveMode, WasmE2eKind.Live))
}

test "W1I E2E: lockdown mode executes WebAssembly via Tier 0 with zero executable memory" (sys: &System) {
    Assert(RunWasmE2eSubprocess(sys, WasmE2eLockdownMode, WasmE2eKind.Lockdown))
}

test "W1I E2E regressions (B1/B2/B3): moving-GC import resync, cross-instance call_indirect, valueOf coercion" (sys: &System) {
    Assert(RunWasmE2eSubprocess(sys, WasmE2eRegMode, WasmE2eKind.Regressions))
}

test "W1K E2E: 10 GiB guarded JS WebAssembly.Memory HW traps, SAB explicit-bounds safety, and 0-alloc fast pure dispatch" (sys: &System) {
    Assert(RunWasmE2eSubprocess(sys, WasmE2eW1kMode, WasmE2eKind.W1kGuardedAndFast))
}

test "W1L E2E: Helios JS O2 direct CodeKindFnWasm calls (0..4 args, method/direct, poly/spoof, coercion, traps, 0-alloc)" (sys: &System) {
    Assert(RunWasmE2eSubprocess(sys, WasmE2eW1lMode, WasmE2eKind.W1lHeliosDirect))
}
