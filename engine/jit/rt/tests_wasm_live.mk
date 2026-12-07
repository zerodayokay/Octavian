// Live native x86-64 WebAssembly execution, hardware 10 GiB guard-page trap-table, explicit-bounds + memory.grow,
// automatic Liftoff -> Tier-2 tier-up, differential parity (`WasmInterp` Tier 0 == `Glint-Wasm` native),
// and W1A `N1` stack-map validation tests (`plan/W1.md`, `L-677`).

import exec_wasm = oct_exec.wasm
import front_wasm = oct_front.wasm
import helios
import helios_ir
import helios_x64
import layout
import masm_x64
import oct_heap.trusted
import oct_heap.word
import oct_platform.cpu
import oct_platform.fault
import oct_platform.vm
import std.mem
import std.proc
import std.raw
import wasm_jit = wasm

// ---- Minimal Wasm Binary Encoder for Native Execution Tests ----

struct WTestBin {
    out: List[u8]
}

WTestBin.New(a: &Arena): WTestBin from a {
    return WTestBin(out: List[u8].New(a))
}

WTestBin.B(mut self, v: u8) {
    self.out.Push(v) else {}
}

WTestBin.Bytes(mut self, xs: []u8) {
    self.out.Extend(xs) else {}
}

WTestBin.Ops(mut self, xs: []int) {
    for x in xs {
        self.B(Trunc[u8](x))
    }
}

WTestBin.Header(mut self) {
    self.Bytes(front_wasm.WasmMagic[..])
    self.Bytes(front_wasm.WasmVersion1[..])
}

WTestBin.U32(mut self, val: u32) {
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

WTestBin.I32(mut self, val: i32) {
    var v := val
    for {
        var b := Trunc[u8](Trunc[u32](v) & 0x7F)
        v = v >> 7
        done := (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0)
        if !done {
            b = b | 0x80
        }
        self.B(b)
        if done {
            break
        }
    }
}

WTestBin.Name(mut self, s: str) {
    bs := s.AsBytes()
    self.U32(Trunc[u32](bs.Len()))
    self.Bytes(bs)
}

WTestBin.ExportFn(mut self, s: str, idx: u32) {
    self.Name(s)
    self.B(0x00)
    self.U32(idx)
}

WTestBin.Sec(mut self, id: u8, payload: []u8) {
    self.B(id)
    self.U32(Trunc[u32](payload.Len()))
    self.Bytes(payload)
}

WTestBin.FuncType(mut self, params: []int, results: []int) {
    self.B(0x60)
    self.U32(Trunc[u32](params.Len()))
    self.Ops(params)
    self.U32(Trunc[u32](results.Len()))
    self.Ops(results)
}

WTestBin.FuncBody(mut self, locals: []int, body: []u8) {
    total := locals.Len() + body.Len() + 1
    self.U32(Trunc[u32](total))
    self.Ops(locals)
    self.Bytes(body)
    self.B(front_wasm.OpEnd)
}

WTestBin.FuncBodyOps(mut self, locals: []int, body: []int) {
    total := locals.Len() + body.Len() + 1
    self.U32(Trunc[u32](total))
    self.Ops(locals)
    self.Ops(body)
    self.B(front_wasm.OpEnd)
}

WTestBin.Done(self): []u8 from self {
    WTestBin(out) := self
    return out.Done()[..]
}

CloseAnd(rt: LiveTierRuntime, tbl: mut trusted.CodeTable, code: int): int {
    rt.CloseStandalone(tbl)
    return code
}

// ---- Test Module Builders ----

// Module 1: Comprehensive Core 2.0 + SIMD128 + Tail-Call + Multi-Value + Indirect Call + Host Import differential module.
// Function indices:
//   0: import "env"."add_host" (i32, i32) -> i32
//   1: export "arith" (i32, i32) -> i32  (add/sub/mul/div_s/rotl/clz/popcnt)
//   2: export "fib" (i32) -> i32         (loop + locals)
//   3: export "br_tab" (i32) -> i32      (br_table)
//   4: export "tail_sum" (i32, i32) -> i32 (return_call O(1) stack!)
//   5: export "overflow_mv" (8x i32) -> (6x i32) (stack overflow params + ret_buf overflow returns!)
//   6: export "f64_ops" (f64, f64) -> f64 (add/mul/max/nearest)
//   7: export "simd_add" (i32, i32) -> i32 (v128.store + i32x4.add + extract_lane)
//   8: export "call_ind" (i32, i32, i32) -> i32 (call_indirect via table0)
//   9: export "call_imp" (i32, i32) -> i32 (calls import 0 + 100)
//  10: helper "sub2" (i32, i32) -> i32   (table0[1])
//  11: export "i64_mul_add" (i64, i64) -> i64
//  12: export "sieve" (i32) -> i32       (magic-multiply constant + variable i32.div_u/rem_u loop)
BuildDiffModule(a: &Arena): []u8 from a {
    var m := WTestBin.New(a)
    m.Header()

    // Type section (7 types)
    var ts := WTestBin.New(a)
    ts.U32(7)
    ts.FuncType([0x7F, 0x7F][..], [0x7F][..])
    ts.FuncType([0x7F][..], [0x7F][..])
    ts.FuncType([0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F][..], [0x7F, 0x7F, 0x7F, 0x7F, 0x7F, 0x7F][..])
    ts.FuncType([0x7C, 0x7C][..], [0x7C][..])
    ts.FuncType([0x7F, 0x7F, 0x7F][..], [0x7F][..])
    ts.FuncType([0x7E, 0x7E][..], [0x7E][..])
    var no_p: [0]int = []
    ts.FuncType(no_p[..], [0x7F][..])
    m.Sec(1, ts.Done())

    // Import section: 1 function import "env"."add_host" : type 0.
    var imps := WTestBin.New(a)
    imps.U32(1)
    imps.Name("env")
    imps.Name("add_host")
    imps.B(0x00)
    imps.U32(0)
    m.Sec(2, imps.Done())

    // Function section: 12 defined functions (func indices 1..12).
    var fns := WTestBin.New(a)
    fns.Ops([12, 0, 1, 1, 0, 2, 3, 0, 4, 0, 0, 5, 1][..])
    m.Sec(3, fns.Done())

    // Table section: 1 funcref table of size 4 (slot 0 = arith, slot 1 = sub2, slot 2 = fib [wrong sig], slot 3 = null).
    var tbls := WTestBin.New(a)
    tbls.Ops([1, 0x70, 0x01, 4, 8][..])
    m.Sec(4, tbls.Done())

    // Memory section: 1 memory (1..4 pages) for SIMD v128 load/store.
    var mems := WTestBin.New(a)
    mems.Ops([1, 0x01, 1, 4][..])
    m.Sec(5, mems.Done())

    // Export section:
    var exps := WTestBin.New(a)
    exps.U32(11)
    exps.ExportFn("arith", 1)
    exps.ExportFn("fib", 2)
    exps.ExportFn("br_tab", 3)
    exps.ExportFn("tail_sum", 4)
    exps.ExportFn("overflow_mv", 5)
    exps.ExportFn("f64_ops", 6)
    exps.ExportFn("simd_add", 7)
    exps.ExportFn("call_ind", 8)
    exps.ExportFn("call_imp", 9)
    exps.ExportFn("i64_mul_add", 11)
    exps.ExportFn("sieve", 12)
    m.Sec(7, exps.Done())

    // Element section: table 0 offset 0 -> [1 (arith), 10 (sub2), 2 (fib)].
    var el := WTestBin.New(a)
    el.Ops([1, 0, 0x41, 0, 0x0B, 3, 1, 10, 2][..])
    m.Sec(9, el.Done())

    // Code section (12 bodies):
    var cs := WTestBin.New(a)
    cs.U32(12)

    // 1: arith(a, b) = ((a * 3 + b) - (a / b)) + popcnt(a) + clz(b) + rotl(a, 5)
    var b1 := WTestBin.New(a)
    b1.Ops([
        0x20, 0, 0x41, 3, 0x6C,
        0x20, 1, 0x6A,
        0x20, 0, 0x20, 1, 0x6D,
        0x6B,
        0x20, 0, 0x69, 0x6A,
        0x20, 1, 0x67, 0x6A,
        0x20, 0, 0x41, 5, 0x77, 0x6A,
    ][..])
    cs.FuncBody([0x00][..], b1.Done())

    // 2: fib(n): locals (1: a=0, 2: b=1, 3: tmp)
    var b2 := WTestBin.New(a)
    b2.Ops([
        0x41, 1, 0x21, 2,
        0x02, 0x40,
        0x03, 0x40,
        0x20, 0, 0x45, 0x0D, 1,
        0x20, 1, 0x20, 2, 0x6A, 0x21, 3,
        0x20, 2, 0x21, 1,
        0x20, 3, 0x21, 2,
        0x20, 0, 0x41, 1, 0x6B, 0x21, 0,
        0x0C, 0,
        0x0B, 0x0B,
        0x20, 1,
    ][..])
    cs.FuncBody([0x01, 0x03, 0x7F][..], b2.Done())

    // 3: br_tab(x): 0->10, 1->20, default->99
    var b3 := WTestBin.New(a)
    b3.Ops([
        0x02, 0x40,
        0x02, 0x40,
        0x02, 0x40,
        0x20, 0,
        0x0E, 3, 0, 1, 2, 2,
        0x0B, 0x41, 10, 0x0F,
        0x0B, 0x41, 20, 0x0F,
        0x0B,
    ][..])
    b3.B(0x41)
    b3.I32(99)
    cs.FuncBody([0x00][..], b3.Done())

    // 4: tail_sum(n, acc): if n == 0 return acc else return_call tail_sum(n-1, acc+n)
    var b4 := WTestBin.New(a)
    b4.Ops([
        0x20, 0, 0x45,
        0x04, 0x7F,
        0x20, 1,
        0x05,
        0x20, 0, 0x41, 1, 0x6B,
        0x20, 1, 0x20, 0, 0x6A,
        0x12, 4,
        0x0B,
    ][..])
    cs.FuncBody([0x00][..], b4.Done())

    // 5: overflow_mv(p0..p7) -> (p0+p7, p1+p6, p2+p5, p3+p4, p6*2, p7*3)
    var b5 := WTestBin.New(a)
    b5.Ops([
        0x20, 0, 0x20, 7, 0x6A,
        0x20, 1, 0x20, 6, 0x6A,
        0x20, 2, 0x20, 5, 0x6A,
        0x20, 3, 0x20, 4, 0x6A,
        0x20, 6, 0x41, 2, 0x6C,
        0x20, 7, 0x41, 3, 0x6C,
    ][..])
    cs.FuncBody([0x00][..], b5.Done())

    // 6: f64_ops(x, y) = f64.nearest(f64.max(x + y, x * y))
    var b6 := WTestBin.New(a)
    b6.Ops([
        0x20, 0, 0x20, 1, 0xA0,
        0x20, 0, 0x20, 1, 0xA2,
        0xA5, 0x9E,
    ][..])
    cs.FuncBody([0x00][..], b6.Done())

    // 7: simd_add(a, b): splat a & b as i32x4, i32x4.add, store to mem[0], load back, extract lane 2.
    var b7 := WTestBin.New(a)
    b7.Ops([0x41, 0][..])
    b7.Ops([0x20, 0, 0xFD, 17][..])
    b7.Ops([0x20, 1, 0xFD, 17][..])
    b7.B(0xFD)
    b7.U32(174)
    b7.Ops([0xFD, 11, 0, 0][..])
    b7.Ops([0x41, 0, 0xFD, 0, 0, 0][..])
    b7.Ops([0xFD, 27, 2][..])
    cs.FuncBody([0x00][..], b7.Done())

    // 8: call_ind(a, b, idx): call_indirect type 0 table 0
    var b8 := WTestBin.New(a)
    b8.Ops([0x20, 0, 0x20, 1, 0x20, 2, 0x11, 0, 0][..])
    cs.FuncBody([0x00][..], b8.Done())

    // 9: call_imp(a, b): call 0 (host add_host) + 100
    var b9 := WTestBin.New(a)
    b9.Ops([0x20, 0, 0x20, 1, 0x10, 0][..])
    b9.B(0x41)
    b9.I32(100)
    b9.B(0x6A)
    cs.FuncBody([0x00][..], b9.Done())

    // 10: sub2(a, b) = a - b
    var b10 := WTestBin.New(a)
    b10.Ops([0x20, 0, 0x20, 1, 0x6B][..])
    cs.FuncBody([0x00][..], b10.Done())

    // 11: i64_mul_add(a, b) = (a * b) + 7
    var b11 := WTestBin.New(a)
    b11.Ops([0x20, 0, 0x20, 1, 0x7E, 0x42, 7, 0x7C][..])
    cs.FuncBody([0x00][..], b11.Done())

    // 12: sieve(n): loops k = 2..n summing (k /u 3) + (k %u 5) + (k /u 7) + (k %u 10) for odd/non-mults
    //     plus variable trial-division prime count (exercises Helios O2 magic-multiply div_u/rem_u + loops).
    //     locals: 0=n, 1=k, 2=d, 3=acc, 4=is_prime
    var b12 := WTestBin.New(a)
    b12.Ops([
        0x41, 2, 0x21, 1,
        0x02, 0x40,
        0x03, 0x40,
        0x20, 1, 0x20, 0, 0x4F, 0x0D, 1,
        0x41, 1, 0x21, 4,
        0x41, 2, 0x21, 2,
        0x02, 0x40,
        0x03, 0x40,
        0x20, 2, 0x20, 2, 0x6C, 0x20, 1, 0x4F, 0x0D, 1,
        0x20, 1, 0x20, 2, 0x70, 0x45,
        0x04, 0x40,
        0x41, 0, 0x21, 4,
        0x0C, 2,
        0x0B,
        0x20, 2, 0x41, 1, 0x6A, 0x21, 2,
        0x0C, 0,
        0x0B, 0x0B,
        0x20, 4,
        0x04, 0x40,
        0x20, 3,
        0x20, 1, 0x41, 3, 0x6E, 0x6A,
        0x20, 1, 0x41, 5, 0x70, 0x6A,
        0x20, 1, 0x41, 7, 0x6E, 0x6A,
        0x20, 1, 0x41, 10, 0x70, 0x6A,
        0x41, 1, 0x6A,
        0x21, 3,
        0x0B,
        0x20, 1, 0x41, 1, 0x6A, 0x21, 1,
        0x0C, 0,
        0x0B, 0x0B,
        0x20, 3,
    ][..])
    cs.FuncBody([0x01, 0x04, 0x7F][..], b12.Done())

    m.Sec(10, cs.Done())
    return m.Done()
}

// Module 2: Linear Memory + Grow + Bulk Fill/Copy + Tier-Up test module.
//   0: export "load32" (i32) -> i32
//   1: export "store32" (i32, i32) -> ()
//   2: export "grow" (i32) -> i32
//   3: export "size" () -> i32
//   4: export "fill" (i32, i32, i32) -> ()
//   5: export "copy" (i32, i32, i32) -> ()
//   6: export "hot_inc" (i32) -> i32
BuildMemTierModule(a: &Arena): []u8 from a {
    var m := WTestBin.New(a)
    m.Header()

    var ts := WTestBin.New(a)
    ts.U32(4)
    var no_p: [0]int = []
    ts.FuncType([0x7F][..], [0x7F][..])
    ts.FuncType([0x7F, 0x7F][..], no_p[..])
    ts.FuncType(no_p[..], [0x7F][..])
    ts.FuncType([0x7F, 0x7F, 0x7F][..], no_p[..])
    m.Sec(1, ts.Done())

    var fns := WTestBin.New(a)
    fns.Ops([7, 0, 1, 0, 2, 3, 3, 0][..])
    m.Sec(3, fns.Done())

    // Memory: initial 1 page, max 4 pages.
    var mems := WTestBin.New(a)
    mems.Ops([1, 0x01, 1, 4][..])
    m.Sec(5, mems.Done())

    var exps := WTestBin.New(a)
    exps.U32(7)
    exps.ExportFn("load32", 0)
    exps.ExportFn("store32", 1)
    exps.ExportFn("grow", 2)
    exps.ExportFn("size", 3)
    exps.ExportFn("fill", 4)
    exps.ExportFn("copy", 5)
    exps.ExportFn("hot_inc", 6)
    m.Sec(7, exps.Done())

    var cs := WTestBin.New(a)
    cs.U32(7)

    // 0: load32(addr) -> i32.load align=2 off=0
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x28, 2, 0][..])
    // 1: store32(addr, val)
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x36, 2, 0][..])
    // 2: grow(delta) -> memory.grow 0
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x40, 0][..])
    // 3: size() -> memory.size 0
    cs.FuncBodyOps([0x00][..], [0x3F, 0][..])
    // 4: fill(dst, val, len) -> memory.fill 0
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x20, 2, 0xFC, 11, 0][..])
    // 5: copy(dst, src, len) -> memory.copy 0 0
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x20, 1, 0x20, 2, 0xFC, 10, 0, 0][..])
    // 6: hot_inc(x) = x + 7
    cs.FuncBodyOps([0x00][..], [0x20, 0, 0x41, 7, 0x6A][..])

    m.Sec(10, cs.Done())
    return m.Done()
}

// ---- Host Callbacks for Differential Parity ----

WasmTestNativeHost(ctx: uint, import_idx: u32, args: []wasm_jit.WasmArgSlot, results: mut []wasm_jit.WasmArgSlot): u8 {
    _ = ctx
    if import_idx != 0 || args.Len() != 2 || results.Len() != 1 {
        return wasm_jit.TrapUnreachable
    }
    a := Trunc[i32](args[0].lo)
    b := Trunc[i32](args[1].lo)
    results[0] = wasm_jit.WasmArgSlot(lo: u64(Trunc[u32](a +% b *% 10)), hi: 0)
    return wasm_jit.TrapNone
}

WasmTestInterpHost(ctx: uint, args: []exec_wasm.WasmVal, results: mut []exec_wasm.WasmVal): ?exec_wasm.WasmTrap {
    _ = ctx
    if args.Len() != 2 || results.Len() != 1 {
        return some(exec_wasm.WasmTrap.Unreachable)
    }
    a := args[0].AsI32()
    b := args[1].AsI32()
    results[0] = exec_wasm.WasmVal.I32(a +% b *% 10)
    return none
}

// ---- Subprocess Runner (isolates singleton `CodeSpace` & `fault.InstallFilter` per test) ----

const WasmChildDiffMode: str = "w1i-child-diff"
const WasmChildGuardTrapMode: str = "w1i-child-guard-trap"
const WasmChildCompactGrowMode: str = "w1i-child-compact-grow"
const WasmChildTierUpMode: str = "w1i-child-tier-up"
const WasmChildStackMapMode: str = "w1i-child-stackmap"

RunWasmSubprocess(sys: &System, mode: str, body: fn(&System): int): bool {
    if !IsWasmJitSupported() {
        return true
    }
    if sys.args.Len() == 3 && sys.args[2] == mode {
        code := body(sys)
        proc.Exit(code)
    }
    out := proc.Run(sys.arena, sys.io, [sys.args[0], sys.args[1], mode][..], b"", 1 << 20) else {
        return false
    }
    if out.code != 0 {
        sys.Print("W1I child {mode} failed with exit code {code}\n", (mode: mode, code: out.code)) else {}
    }
    return out.code == 0
}

// Helper: compares native `CallWasmNative` against Tier 0 `WasmStore.CallExport` bit-for-bit!
CheckParity(
    a: &Arena,
    rt: mut LiveTierRuntime,
    tbl: mut trusted.CodeTable,
    nat_inst: u32,
    store: mut exec_wasm.WasmStore,
    interp_inst: u32,
    name: str,
    args: []exec_wasm.WasmVal,
    res_count: int,
): bool {
    alloc := a.Alloc()
    fidx := rt.FindWasmExportFunc(nat_inst, name) else { return false }
    var nargs := List[wasm_jit.WasmArgSlot].New(a)
    for v in args {
        nargs.Push(wasm_jit.WasmArgSlot(lo: v.lo, hi: v.hi)) else { return false }
    }
    var nres := List[wasm_jit.WasmArgSlot].New(a)
    nres.Resize(res_count, wasm_jit.WasmArgSlot(lo: 0, hi: 0)) else { return false }

    nat_trap := rt.CallWasmNative(tbl, nat_inst, fidx, nargs.Items(), nres.ItemsMut())
    var interp_res := store.CallExport(alloc, interp_inst, name, args) else {
        return nat_trap != wasm_jit.TrapNone
    }
    defer interp_res.Free(alloc)
    if nat_trap != wasm_jit.TrapNone || interp_res.Len() != res_count {
        return false
    }
    for i in 0..res_count {
        if nres[i].lo != interp_res[i].lo || nres[i].hi != interp_res[i].hi {
            return false
        }
    }
    return true
}

RunDiffSuite(
    a: &Arena,
    rt: mut LiveTierRuntime,
    tbl: mut trusted.CodeTable,
    ni: u32,
    store: mut exec_wasm.WasmStore,
    ii: u32,
): int {
    // 1. Arithmetic & bitops + div-by-zero trap parity
    if !CheckParity(a, rt, tbl, ni, store, ii, "arith", [exec_wasm.WasmVal.I32(42), exec_wasm.WasmVal.I32(5)][..], 1) { return 10 }
    if !CheckParity(a, rt, tbl, ni, store, ii, "arith", [exec_wasm.WasmVal.I32(-123), exec_wasm.WasmVal.I32(7)][..], 1) { return 11 }
    if !CheckParity(a, rt, tbl, ni, store, ii, "arith", [exec_wasm.WasmVal.I32(10), exec_wasm.WasmVal.I32(0)][..], 1) { return 12 }

    // 2. Loops (`fib(20) == 6765`) & `sieve(200)` (magic-multiply div_u/rem_u + nested loops)
    if !CheckParity(a, rt, tbl, ni, store, ii, "fib", [exec_wasm.WasmVal.I32(20)][..], 1) { return 13 }
    if !CheckParity(a, rt, tbl, ni, store, ii, "sieve", [exec_wasm.WasmVal.I32(200)][..], 1) { return 28 }

    // 3. `br_table`
    for k in 0..5 {
        if !CheckParity(a, rt, tbl, ni, store, ii, "br_tab", [exec_wasm.WasmVal.I32(Trunc[i32](k))][..], 1) { return 14 }
    }

    // 4. O(1)-stack tail call (`tail_sum(20000, 0) == 200010000`)
    if !CheckParity(a, rt, tbl, ni, store, ii, "tail_sum", [exec_wasm.WasmVal.I32(20000), exec_wasm.WasmVal.I32(0)][..], 1) { return 15 }

    // 5. Multi-value overflow params (8 params) + overflow returns (6 results)
    ovf_args := [
        exec_wasm.WasmVal.I32(1), exec_wasm.WasmVal.I32(2), exec_wasm.WasmVal.I32(3), exec_wasm.WasmVal.I32(4),
        exec_wasm.WasmVal.I32(5), exec_wasm.WasmVal.I32(6), exec_wasm.WasmVal.I32(7), exec_wasm.WasmVal.I32(8),
    ]
    if !CheckParity(a, rt, tbl, ni, store, ii, "overflow_mv", ovf_args[..], 6) { return 16 }

    // 6. Floating point `f64_ops`
    if !CheckParity(a, rt, tbl, ni, store, ii, "f64_ops", [exec_wasm.WasmVal.F64(3.5), exec_wasm.WasmVal.F64(2.25)][..], 1) { return 17 }

    // 7. SIMD128 `i32x4.add` + `v128.store`/`v128.load`
    if !CheckParity(a, rt, tbl, ni, store, ii, "simd_add", [exec_wasm.WasmVal.I32(100), exec_wasm.WasmVal.I32(234)][..], 1) { return 18 }

    // 8. `call_indirect` (valid slot 0, valid slot 1, sig mismatch slot 2, null slot 3, OOB slot 9)
    if !CheckParity(a, rt, tbl, ni, store, ii, "call_ind", [exec_wasm.WasmVal.I32(15), exec_wasm.WasmVal.I32(4), exec_wasm.WasmVal.I32(0)][..], 1) { return 19 }
    if !CheckParity(a, rt, tbl, ni, store, ii, "call_ind", [exec_wasm.WasmVal.I32(15), exec_wasm.WasmVal.I32(4), exec_wasm.WasmVal.I32(1)][..], 1) { return 20 }
    ci_idx := rt.FindWasmExportFunc(ni, "call_ind") else { return 20 }
    var r1: [1]wasm_jit.WasmArgSlot = [wasm_jit.WasmArgSlot(lo: 0, hi: 0)]
    t_sig := rt.CallWasmNative(tbl, ni, ci_idx, [wasm_jit.WasmArgSlot(lo: 1, hi: 0), wasm_jit.WasmArgSlot(lo: 2, hi: 0), wasm_jit.WasmArgSlot(lo: 2, hi: 0)][..], mut r1[..])
    if t_sig != wasm_jit.TrapIndirectCallTypeMismatch { return 21 }
    t_null := rt.CallWasmNative(tbl, ni, ci_idx, [wasm_jit.WasmArgSlot(lo: 1, hi: 0), wasm_jit.WasmArgSlot(lo: 2, hi: 0), wasm_jit.WasmArgSlot(lo: 3, hi: 0)][..], mut r1[..])
    if t_null != wasm_jit.TrapIndirectCallNull { return 22 }
    t_oob := rt.CallWasmNative(tbl, ni, ci_idx, [wasm_jit.WasmArgSlot(lo: 1, hi: 0), wasm_jit.WasmArgSlot(lo: 2, hi: 0), wasm_jit.WasmArgSlot(lo: 9, hi: 0)][..], mut r1[..])
    if t_oob != wasm_jit.TrapTableOutOfBounds { return 23 }

    // 9. Imported host function call via `EmitWasmImportBridge`
    if !CheckParity(a, rt, tbl, ni, store, ii, "call_imp", [exec_wasm.WasmVal.I32(7), exec_wasm.WasmVal.I32(9)][..], 1) { return 24 }

    // 10. 64-bit `i64_mul_add`
    if !CheckParity(a, rt, tbl, ni, store, ii, "i64_mul_add", [exec_wasm.WasmVal.I64(1_000_000), exec_wasm.WasmVal.I64(2_000_000)][..], 1) { return 25 }
    return 0
}

// ---- Child Test Bodies ----

ChildDiffParity(sys: &System): int {
    a := sys.arena
    alloc := a.Alloc()
    bytes := BuildDiffModule(a)

    var tbl := trusted.CodeTable.New(256, 64) else { return 1 }
    defer tbl.Release()
    var blk := trusted.AgentBlock.NewUnpublished() else { return 2 }
    defer { _ = blk.Free() }
    var ag := blk.Split()
    cfg := LiveTierConfig(features: cpu.FeatureSet.Baseline, cluster_id: 1, blinding_seed: 0x1111, step_budget: 0, spectre_index_mask: false)
    var rt := LiveTierRuntime.New(a, alloc, ag.AgentPoke(), cfg)
    // High budget on `ni` ensures Pass 1 runs 100% pure Tier 1 `Glint-Wasm` Liftoff (even 20,000-deep tail_sum).
    rt.SetWasmTierUpBudget(100_000)

    mh := rt.CompileWasmNative(mut tbl, bytes, false) else { return CloseAnd(rt, mut tbl, 3) }
    ni := rt.InstantiateWasmNative(mut tbl, mh, some(WasmTestNativeHost), 0) else { return CloseAnd(rt, mut tbl, 4) }

    // Tier 0 differential oracle (`oct_exec.wasm.WasmStore`).
    var store := exec_wasm.WasmStore.New(alloc)
    defer store.Free(alloc)
    im := store.AddModule(alloc, bytes) else { return CloseAnd(rt, mut tbl, 5) }
    p_ty := [front_wasm.ValType.I32, front_wasm.ValType.I32]
    r_ty := [front_wasm.ValType.I32]
    h_addr := store.AddHostFunc(alloc, p_ty[..], r_ty[..], WasmTestInterpHost, 0) else { return CloseAnd(rt, mut tbl, 6) }
    imp_list := [exec_wasm.WasmImportVal(kind: exec_wasm.WasmExternalKind.Func, addr: h_addr)]
    ii := store.Instantiate(alloc, im, imp_list[..]) else { return CloseAnd(rt, mut tbl, 7) }

    // Pass 1: Pure Tier 1 `Glint-Wasm` Liftoff == Tier 0 `WasmInterp`
    rc1 := RunDiffSuite(a, mut rt, mut tbl, ni, mut store, ii)
    if rc1 != 0 {
        return CloseAnd(rt, mut tbl, rc1)
    }
    if rt.WasmStats().tier_up_count != 0 {
        return CloseAnd(rt, mut tbl, 29)
    }
    pc_arith_t1 := rt.WasmInstFuncPc(ni, 1)
    pc_sieve_t1 := rt.WasmInstFuncPc(ni, 12)
    pc_tail_t1 := rt.WasmInstFuncPc(ni, 4)

    // Pass 2: Instantiate `ni2` with budget=1 to promote every function to Tier 2 `Helios-Wasm O2`!
    rt.SetWasmTierUpBudget(1)
    ni2 := rt.InstantiateWasmNative(mut tbl, mh, some(WasmTestNativeHost), 0) else { return CloseAnd(rt, mut tbl, 30) }
    rc2 := RunDiffSuite(a, mut rt, mut tbl, ni2, mut store, ii)
    if rc2 != 0 {
        return CloseAnd(rt, mut tbl, 40 + rc2)
    }
    // Verify Tier 2 `Helios-Wasm O2` promoted the hot functions and swapped PCs in `func_table`.
    st_mid := rt.WasmStats()
    if st_mid.tier_up_count < 10 ||
        rt.WasmInstFuncPc(ni2, 1) == pc_arith_t1 ||
        rt.WasmInstFuncPc(ni2, 12) == pc_sieve_t1 ||
        rt.WasmInstFuncPc(ni2, 4) == pc_tail_t1 {
        return CloseAnd(rt, mut tbl, 31)
    }

    // Pass 3: Execute every function directly on freshly installed Tier 2 `Helios-Wasm O2` peak code == Tier 0!
    rc3 := RunDiffSuite(a, mut rt, mut tbl, ni2, mut store, ii)
    if rc3 != 0 {
        return CloseAnd(rt, mut tbl, 80 + rc3)
    }

    stats := rt.WasmStats()
    if stats.modules_compiled != 1 || stats.native_calls < 45 || stats.tier_up_count < 10 {
        return CloseAnd(rt, mut tbl, 26)
    }
    rt.CloseStandalone(mut tbl)
    if vm.CodeRegionCount() != 0 || fault.TrapSiteCount() != 0 {
        return 27
    }
    return 0
}

ChildGuardPageTrap(sys: &System): int {
    a := sys.arena
    fault.InstallFilter()
    defer { _ = fault.ReleaseFilter() }

    bytes := BuildMemTierModule(a)
    var tbl := trusted.CodeTable.New(256, 64) else { return 1 }
    defer tbl.Release()
    var blk := trusted.AgentBlock.NewUnpublished() else { return 2 }
    defer { _ = blk.Free() }
    var ag := blk.Split()
    cfg := LiveTierConfig(features: cpu.FeatureSet.Baseline, cluster_id: 2, blinding_seed: 0x2222, step_budget: 0, spectre_index_mask: false)
    var rt := LiveTierRuntime.New(a, a.Alloc(), ag.AgentPoke(), cfg)
    rt.SetWasmTierUpBudget(4)

    mh := rt.CompileWasmNative(mut tbl, bytes, true) else { return CloseAnd(rt, mut tbl, 3) }
    ni := rt.InstantiateWasmNative(mut tbl, mh, none, 0) else { return CloseAnd(rt, mut tbl, 4) }

    st0 := rt.WasmStats()
    if st0.trap_sites_registered == 0 || st0.guarded_memories != 1 || fault.TrapSiteCount() == 0 {
        return CloseAnd(rt, mut tbl, 5)
    }

    fn_load := rt.FindWasmExportFunc(ni, "load32") else { return CloseAnd(rt, mut tbl, 5) }
    fn_store := rt.FindWasmExportFunc(ni, "store32") else { return CloseAnd(rt, mut tbl, 5) }
    pc_load_t1 := rt.WasmInstFuncPc(ni, fn_load)
    pc_store_t1 := rt.WasmInstFuncPc(ni, fn_store)
    var no_res: [0]wasm_jit.WasmArgSlot = []
    var res: [1]wasm_jit.WasmArgSlot = [wasm_jit.WasmArgSlot(lo: 0, hi: 0)]

    // ---- Tier 1 Liftoff guarded 10 GiB hardware trap verification ----
    t1 := rt.CallWasmNative(mut tbl, ni, fn_store, [wasm_jit.WasmArgSlot(lo: 65532, hi: 0), wasm_jit.WasmArgSlot(lo: 0x1234_5678, hi: 0)][..], mut no_res[..])
    if t1 != wasm_jit.TrapNone { return CloseAnd(rt, mut tbl, 6) }
    t2 := rt.CallWasmNative(mut tbl, ni, fn_load, [wasm_jit.WasmArgSlot(lo: 65532, hi: 0)][..], mut res[..])
    if t2 != wasm_jit.TrapNone || res[0].lo != 0x1234_5678 { return CloseAnd(rt, mut tbl, 7) }

    // OOB hardware guard-page trap at offset 65536 (first uncommitted byte of 10 GiB guard region)!
    t_oob := rt.CallWasmNative(mut tbl, ni, fn_load, [wasm_jit.WasmArgSlot(lo: 65536, hi: 0)][..], mut res[..])
    if t_oob != wasm_jit.TrapOutOfBounds { return CloseAnd(rt, mut tbl, 8) }

    // OOB hardware guard-page store at offset 1_000_000 -> redirects to `TrapOutOfBounds` cleanly!
    t_oob_st := rt.CallWasmNative(mut tbl, ni, fn_store, [wasm_jit.WasmArgSlot(lo: 1_000_000, hi: 0), wasm_jit.WasmArgSlot(lo: 99, hi: 0)][..], mut no_res[..])
    if t_oob_st != wasm_jit.TrapOutOfBounds { return CloseAnd(rt, mut tbl, 9) }

    // Engine & linear memory stay 100% healthy after recovering from Tier 1 hardware guard-page traps!
    t3 := rt.CallWasmNative(mut tbl, ni, fn_load, [wasm_jit.WasmArgSlot(lo: 65532, hi: 0)][..], mut res[..])
    if t3 != wasm_jit.TrapNone || res[0].lo != 0x1234_5678 { return CloseAnd(rt, mut tbl, 10) }

    // ---- Promote both `load32` and `store32` to Tier 2 `Helios-Wasm O2` & verify 10 GiB hardware traps! ----
    for _ in 0..4 {
        ts := rt.CallWasmNative(mut tbl, ni, fn_store, [wasm_jit.WasmArgSlot(lo: 65532, hi: 0), wasm_jit.WasmArgSlot(lo: 0x2468_ACE0, hi: 0)][..], mut no_res[..])
        if ts != wasm_jit.TrapNone { return CloseAnd(rt, mut tbl, 12) }
        tl := rt.CallWasmNative(mut tbl, ni, fn_load, [wasm_jit.WasmArgSlot(lo: 65532, hi: 0)][..], mut res[..])
        if tl != wasm_jit.TrapNone || res[0].lo != 0x2468_ACE0 { return CloseAnd(rt, mut tbl, 13) }
    }
    if rt.WasmStats().tier_up_count < 2 ||
        rt.WasmInstFuncPc(ni, fn_load) == pc_load_t1 ||
        rt.WasmInstFuncPc(ni, fn_store) == pc_store_t1 {
        return CloseAnd(rt, mut tbl, 14)
    }
    // Tier 2 Helios O2 OOB hardware guard-page load & store traps + recovery!
    t2_oob := rt.CallWasmNative(mut tbl, ni, fn_load, [wasm_jit.WasmArgSlot(lo: 65536, hi: 0)][..], mut res[..])
    if t2_oob != wasm_jit.TrapOutOfBounds { return CloseAnd(rt, mut tbl, 15) }
    t2_oob_st := rt.CallWasmNative(mut tbl, ni, fn_store, [wasm_jit.WasmArgSlot(lo: 1_000_000, hi: 0), wasm_jit.WasmArgSlot(lo: 77, hi: 0)][..], mut no_res[..])
    if t2_oob_st != wasm_jit.TrapOutOfBounds { return CloseAnd(rt, mut tbl, 16) }
    t2_ok := rt.CallWasmNative(mut tbl, ni, fn_load, [wasm_jit.WasmArgSlot(lo: 65532, hi: 0)][..], mut res[..])
    if t2_ok != wasm_jit.TrapNone || res[0].lo != 0x2468_ACE0 { return CloseAnd(rt, mut tbl, 17) }

    rt.CloseStandalone(mut tbl)
    if fault.TrapSiteCount() != 0 || vm.CodeRegionCount() != 0 {
        return 11
    }
    return 0
}

ChildCompactGrow(sys: &System): int {
    a := sys.arena
    bytes := BuildMemTierModule(a)
    var tbl := trusted.CodeTable.New(256, 64) else { return 1 }
    defer tbl.Release()
    var blk := trusted.AgentBlock.NewUnpublished() else { return 2 }
    defer { _ = blk.Free() }
    var ag := blk.Split()
    cfg := LiveTierConfig(features: cpu.FeatureSet.Baseline, cluster_id: 3, blinding_seed: 0x3333, step_budget: 0, spectre_index_mask: false)
    var rt := LiveTierRuntime.New(a, a.Alloc(), ag.AgentPoke(), cfg)

    mh := rt.CompileWasmNative(mut tbl, bytes, false) else { return CloseAnd(rt, mut tbl, 3) }
    ni := rt.InstantiateWasmNative(mut tbl, mh, none, 0) else { return CloseAnd(rt, mut tbl, 4) }

    fn_load := rt.FindWasmExportFunc(ni, "load32") else { return CloseAnd(rt, mut tbl, 4) }
    fn_store := rt.FindWasmExportFunc(ni, "store32") else { return CloseAnd(rt, mut tbl, 4) }
    fn_grow := rt.FindWasmExportFunc(ni, "grow") else { return CloseAnd(rt, mut tbl, 4) }
    fn_size := rt.FindWasmExportFunc(ni, "size") else { return CloseAnd(rt, mut tbl, 4) }
    fn_fill := rt.FindWasmExportFunc(ni, "fill") else { return CloseAnd(rt, mut tbl, 4) }
    fn_copy := rt.FindWasmExportFunc(ni, "copy") else { return CloseAnd(rt, mut tbl, 4) }
    var no_res: [0]wasm_jit.WasmArgSlot = []
    var res: [1]wasm_jit.WasmArgSlot = [wasm_jit.WasmArgSlot(lo: 0, hi: 0)]

    // Before grow: offset 65536 traps with explicit-bounds `TrapOutOfBounds`.
    t_oob := rt.CallWasmNative(mut tbl, ni, fn_load, [wasm_jit.WasmArgSlot(lo: 65536, hi: 0)][..], mut res[..])
    if t_oob != wasm_jit.TrapOutOfBounds { return CloseAnd(rt, mut tbl, 5) }

    // `memory.grow(1)` -> returns old size 1; `memory.size()` -> 2.
    t_grow := rt.CallWasmNative(mut tbl, ni, fn_grow, [wasm_jit.WasmArgSlot(lo: 1, hi: 0)][..], mut res[..])
    if t_grow != wasm_jit.TrapNone || res[0].lo != 1 { return CloseAnd(rt, mut tbl, 6) }
    var no_a: [0]wasm_jit.WasmArgSlot = []
    t_sz := rt.CallWasmNative(mut tbl, ni, fn_size, no_a[..], mut res[..])
    if t_sz != wasm_jit.TrapNone || res[0].lo != 2 { return CloseAnd(rt, mut tbl, 7) }

    // After grow: store + load at offset 65536 now succeeds!
    t_st := rt.CallWasmNative(mut tbl, ni, fn_store, [wasm_jit.WasmArgSlot(lo: 65536, hi: 0), wasm_jit.WasmArgSlot(lo: 0xDEAD_BEEF, hi: 0)][..], mut no_res[..])
    if t_st != wasm_jit.TrapNone { return CloseAnd(rt, mut tbl, 8) }
    t_ld := rt.CallWasmNative(mut tbl, ni, fn_load, [wasm_jit.WasmArgSlot(lo: 65536, hi: 0)][..], mut res[..])
    if t_ld != wasm_jit.TrapNone || res[0].lo != 0xDEAD_BEEF { return CloseAnd(rt, mut tbl, 9) }

    // Bulk `memory.fill` + `memory.copy` verification via `WasmInstMemRead`.
    t_fill := rt.CallWasmNative(mut tbl, ni, fn_fill, [wasm_jit.WasmArgSlot(lo: 16, hi: 0), wasm_jit.WasmArgSlot(lo: 0xAB, hi: 0), wasm_jit.WasmArgSlot(lo: 8, hi: 0)][..], mut no_res[..])
    if t_fill != wasm_jit.TrapNone { return CloseAnd(rt, mut tbl, 10) }
    t_cp := rt.CallWasmNative(mut tbl, ni, fn_copy, [wasm_jit.WasmArgSlot(lo: 65600, hi: 0), wasm_jit.WasmArgSlot(lo: 16, hi: 0), wasm_jit.WasmArgSlot(lo: 8, hi: 0)][..], mut no_res[..])
    if t_cp != wasm_jit.TrapNone { return CloseAnd(rt, mut tbl, 11) }
    var check_b: [8]u8 = [0; 8]
    if !rt.WasmInstMemRead(ni, 65600, mut check_b[..]) { return CloseAnd(rt, mut tbl, 12) }
    for b in check_b {
        if b != 0xAB { return CloseAnd(rt, mut tbl, 13) }
    }

    rt.CloseStandalone(mut tbl)
    if vm.CodeRegionCount() != 0 { return 14 }
    return 0
}

ChildAutoTierUp(sys: &System): int {
    a := sys.arena
    bytes := BuildMemTierModule(a)
    var tbl := trusted.CodeTable.New(256, 64) else { return 1 }
    defer tbl.Release()
    var blk := trusted.AgentBlock.NewUnpublished() else { return 2 }
    defer { _ = blk.Free() }
    var ag := blk.Split()
    cfg := LiveTierConfig(features: cpu.FeatureSet.Baseline, cluster_id: 4, blinding_seed: 0x4444, step_budget: 0, spectre_index_mask: false)
    var rt := LiveTierRuntime.New(a, a.Alloc(), ag.AgentPoke(), cfg)
    rt.SetWasmTierUpBudget(5)

    mh := rt.CompileWasmNative(mut tbl, bytes, false) else { return CloseAnd(rt, mut tbl, 3) }
    ni := rt.InstantiateWasmNative(mut tbl, mh, none, 0) else { return CloseAnd(rt, mut tbl, 4) }

    fn_hot := rt.FindWasmExportFunc(ni, "hot_inc") else { return CloseAnd(rt, mut tbl, 4) }
    pc_before := rt.WasmInstFuncPc(ni, fn_hot)
    if pc_before == 0 { return CloseAnd(rt, mut tbl, 5) }

    var res: [1]wasm_jit.WasmArgSlot = [wasm_jit.WasmArgSlot(lo: 0, hi: 0)]
    for i in 0..12 {
        tr := rt.CallWasmNative(mut tbl, ni, fn_hot, [wasm_jit.WasmArgSlot(lo: Cast[u64](i), hi: 0)][..], mut res[..])
        if tr != wasm_jit.TrapNone || res[0].lo != Cast[u64](i + 7) {
            return CloseAnd(rt, mut tbl, 6)
        }
    }

    pc_after := rt.WasmInstFuncPc(ni, fn_hot)
    st := rt.WasmStats()
    if st.tier_up_count != 1 || pc_after == 0 || pc_after == pc_before {
        return CloseAnd(rt, mut tbl, 7)
    }
    // Verify post-tier-up Tier 2 code executes cleanly without re-triggering tier-up.
    for i in 100..110 {
        tr := rt.CallWasmNative(mut tbl, ni, fn_hot, [wasm_jit.WasmArgSlot(lo: Cast[u64](i), hi: 0)][..], mut res[..])
        if tr != wasm_jit.TrapNone || res[0].lo != Cast[u64](i + 7) {
            return CloseAnd(rt, mut tbl, 8)
        }
    }
    if rt.WasmStats().tier_up_count != 1 {
        return CloseAnd(rt, mut tbl, 9)
    }
    rt.CloseStandalone(mut tbl)
    if vm.CodeRegionCount() != 0 { return 10 }
    return 0
}

ChildStackMapAndHooksMem(sys: &System): int {
    a := sys.arena
    bytes := BuildMemTierModule(a)
    var tbl := trusted.CodeTable.New(256, 64) else { return 1 }
    defer tbl.Release()
    var blk := trusted.AgentBlock.NewUnpublished() else { return 2 }
    defer { _ = blk.Free() }
    var ag := blk.Split()
    cfg := LiveTierConfig(features: cpu.FeatureSet.Baseline, cluster_id: 5, blinding_seed: 0x5555, step_budget: 0, spectre_index_mask: false)
    var rt := LiveTierRuntime.New(a, a.Alloc(), ag.AgentPoke(), cfg)

    // 1. W1A `N1` invariant: malformed stack-map words must fail `InstallWasmCodeObject` with Verify before publish!
    var m := front_wasm.ValidateModule(a.Alloc(), bytes) else { return CloseAnd(rt, mut tbl, 3) }
    defer m.Free(a.Alloc())
    opts := wasm_jit.CompileOptions.Default(cpu.FeatureSet.Baseline, wasm_jit.HostTargetOs())
    compiled := wasm_jit.CompileLiftoff(a, &m, 6, opts) else { return CloseAnd(rt, mut tbl, 4) }
    bad_smap: [1]u32 = [0xFFFF_FFFF]
    var rejected := false
    if s := rt.StateMut() {
        _ = s.InstallWasmCodeObject(mut tbl, &compiled, bad_smap[..], 6, "oct:wasm:badmap") else err {
            rejected = err.kind == layout.CompileErrorKind.Verify
        }
    }
    if !rejected {
        return CloseAnd(rt, mut tbl, 5)
    }

    // 2. `WasmHooks.AllocMem` / `GrowMem` / `MemByteLen` / `MemRead` / `MemWrite` over 10 GiB guarded `WasmLinearRegion` + 16-memory cap.
    hooks := rt.WasmHooks()
    mid := hooks.AllocMem(1, 3)
    if mid == 0 || hooks.MemByteLen(mid) != 65_536 { return CloseAnd(rt, mut tbl, 6) }
    payload: [4]u8 = [0xCA, 0xFE, 0xBA, 0xBE]
    if !hooks.MemWrite(mid, 1024, payload[..]) { return CloseAnd(rt, mut tbl, 7) }
    var got: [4]u8 = [0; 4]
    if !hooks.MemRead(mid, 1024, mut got[..]) { return CloseAnd(rt, mut tbl, 8) }
    for i in 0..4 {
        if got[i] != payload[i] { return CloseAnd(rt, mut tbl, 9) }
    }
    // OOB write/read rejected safely without touching guard page.
    if hooks.MemWrite(mid, 65536, payload[..]) || hooks.MemRead(mid, 65536, mut got[..]) {
        return CloseAnd(rt, mut tbl, 10)
    }
    // In-place grow preserves bytes, extends byte length, and respects max_pages cap.
    if hooks.GrowMem(mid, 1) != 1 || hooks.MemByteLen(mid) != 131_072 {
        return CloseAnd(rt, mut tbl, 12)
    }
    if !hooks.MemRead(mid, 1024, mut got[..]) || got[0] != 0xCA || got[3] != 0xBE {
        return CloseAnd(rt, mut tbl, 13)
    }
    if !hooks.MemWrite(mid, 65536, payload[..]) || !hooks.MemRead(mid, 65536, mut got[..]) || got[1] != 0xFE {
        return CloseAnd(rt, mut tbl, 14)
    }
    if hooks.GrowMem(mid, 2) != -1 || hooks.MemByteLen(mid) != 131_072 {
        return CloseAnd(rt, mut tbl, 15)
    }
    // Cap at `MaxGuardedWasmMemories` (16 total): 15 more succeed, 17th returns 0 cleanly.
    for _ in 1..MaxGuardedWasmMemories {
        if hooks.AllocMem(0, 1) == 0 {
            return CloseAnd(rt, mut tbl, 16)
        }
    }
    if hooks.AllocMem(0, 1) != 0 {
        return CloseAnd(rt, mut tbl, 17)
    }

    rt.CloseStandalone(mut tbl)
    if vm.CodeRegionCount() != 0 || fault.TrapSiteCount() != 0 { return 11 }
    return 0
}

// ---- Test Entry Points ----

test "W1I: NativeWasmInst offset 0 invariant and 17-entry C-ABI WasmHelperTable" (sys: &System) {
    _ = sys
    Assert(WasmDefaultTierUpBudget == 100)
    Assert(mem.OffsetOf[NativeWasmInst]("vm_ctx") == 0)
    ht := BuildWasmHelperTable()
    Assert(ht.mem_grow != 0 && ht.mem_copy != 0 && ht.mem_fill != 0 && ht.mem_init != 0 && ht.data_drop != 0)
    Assert(ht.table_get != 0 && ht.table_set != 0 && ht.table_size != 0 && ht.table_grow != 0)
    Assert(ht.table_fill != 0 && ht.table_copy != 0 && ht.table_init != 0 && ht.elem_drop != 0)
    Assert(ht.tier_up != 0 && ht.call_import != 0 && ht.trap_report != 0 && ht.ref_func != 0)
    Assert(raw.Addr(raw.Of(&ht)) != 0)
    // B4 zero-address guards: never jump to null inside CallNativeCode!
    Assert(CallWasmEntryStub(0, 1, 1, 1) == u64(wasm_jit.TrapIndirectCallNull))
    Assert(CallWasmEntryStub(1, 0, 1, 1) == u64(wasm_jit.TrapIndirectCallNull))
    Assert(CallWasmEntryStub(1, 1, 0, 1) == u64(wasm_jit.TrapIndirectCallNull))
    Assert(CallWasmEntryStub(1, 1, 1, 0) == u64(wasm_jit.TrapIndirectCallNull))
    Assert(CallWasmFastJsWrapper(0, 1, 1, 0, 1) == word.Fallback)
    Assert(CallWasmFastJsWrapper(1, 0, 1, 0, 1) == word.Fallback)
    Assert(CallWasmFastJsWrapper(1, 1, 0, 0, 1) == word.Fallback)
    Assert(CallWasmFastJsWrapper(1, 1, 1, 1, 0) == word.Fallback)
}

test "W1I: 3-tier differential parity (Tier 0 WasmInterp == Tier 1 Glint-Wasm == Tier 2 Helios-Wasm O2)" (sys: &System) {
    Assert(RunWasmSubprocess(sys, WasmChildDiffMode, ChildDiffParity))
}

test "W1I: live 10 GiB hardware guard-page trap-table redirect in Tier 1 Liftoff & Tier 2 Helios O2" (sys: &System) {
    Assert(RunWasmSubprocess(sys, WasmChildGuardTrapMode, ChildGuardPageTrap))
}

test "W1I: live explicit-bounds OOB trap, memory.grow, and bulk memory fill/copy" (sys: &System) {
    Assert(RunWasmSubprocess(sys, WasmChildCompactGrowMode, ChildCompactGrow))
}

test "W1I: live automatic Liftoff -> Tier 2 tier-up updates func_table atomically" (sys: &System) {
    Assert(RunWasmSubprocess(sys, WasmChildTierUpMode, ChildAutoTierUp))
}

test "W1I: W1A N1 stack-map install validation and guarded WasmHooks.MemRead/MemWrite" (sys: &System) {
    Assert(RunWasmSubprocess(sys, WasmChildStackMapMode, ChildStackMapAndHooksMem))
}

test "W1L: Helios direct Wasm CallFast cluster entry, Win64 inline hint, and SysV fallback lowering" (sys: &System) {
    a := sys.arena
    Assert(HeliosClusterHelperAddr(helios_x64.HeliosClusterWasmDirect) != 0)

    // Verify `LowClusterSource.HostEntry(LowHostWasmDirect)` exposes exact safepoint/throw/script flags.
    empty_src := helios.LowClusterSource.Empty()
    desc := empty_src.HostEntry(helios.LowHostWasmDirect).Must()
    Assert(desc.entry == helios.LowHostWasmDirect)
    Assert(desc.values)
    want_flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
    Assert(desc.flags == want_flags)

    no_blocks: [0]helios_ir.BlockId = []
    call_imm := helios.LowHostEntryBit | u64(helios.LowHostWasmDirect)
    abis: [2]helios_ir.Abi = [helios_ir.Abi.Win64, helios_ir.Abi.SysV]

    for abi in abis {
        // Test 0, 1, 2, 3, and 4 Wasm arguments (`nins = 2..6`).
        for argc in 0..5 {
            var g := helios_ir.Graph.New(a)
            blk := try g.AddBlock()
            var params := List[helios_ir.NodeId].New(a)
            for k in 0..(2 + argc) {
                p := try g.AddImm(blk, helios_ir.Op.Param, helios_ir.Rep.Tagged, Cast[u64](k), helios_ir.NoInputs)
                params.Push(p) else { Assert(false) }
            }
            c := try g.AddImm(blk, helios_ir.Op.CallFast, helios_ir.Rep.Tagged, call_imm, params.Items())
            try g.SetFlags(c, want_flags)
            _ = try g.SetTerminator(blk, helios_ir.Op.Return, [c][..], no_blocks[..])

            order: [1]u32 = [blk]
            mf := try helios_ir.MachLift(&g, order[..], abi, a)
            var found := 0
            for ii in 0..mf.InstCount() {
                ins := mf.InstAt(Trunc[u32](ii))
                if ins.node == c {
                    found += 1
                    Assert((ins.flags & helios_ir.InstCallJs) != 0)
                    Assert((ins.flags & helios_ir.InstSafepoint) != 0)
                    want_clob := helios_ir.JsCallClobbers().Minus(helios_ir.RegSet.OfGpr(helios_ir.Gpr.Rax))
                    Assert(ins.clobbers.bits == want_clob.bits)
                }
            }
            Assert(found == 1)

            empty_ledger := helios.ReprLedger.Empty()
            opts := helios_x64.CompilePipelineOptions.Default(helios.PipelineMode.O2, abi, 17)
            art := try helios_x64.CompileGraphPipeline(a, mut g, &empty_ledger, opts)
            Assert(art.code_len > 0)
            var wasm_relocs := 0
            for r in art.relocs {
                if r.kind == masm_x64.RelocKind.Abs64Cluster && r.arg == helios_x64.HeliosClusterWasmDirect {
                    wasm_relocs += 1
                }
            }
            Assert(wasm_relocs == 1)
        }
    }

    // Verify Win64 inline pure-scalar direct Wasm call hint path emits both inline fast path and out-of-line slow/trap shims.
    empty_ledger_w := helios.ReprLedger.Empty()
    opts_w := helios_x64.CompilePipelineOptions.Default(helios.PipelineMode.O2, helios_ir.Abi.Win64, 19)
    no_hints: [0]helios_x64.PipeWasmCallFast = []
    var gi1 := helios_ir.Graph.New(a)
    bi1 := try gi1.AddBlock()
    q0 := try gi1.AddImm(bi1, helios_ir.Op.Param, helios_ir.Rep.Tagged, 0, helios_ir.NoInputs)
    q1 := try gi1.AddImm(bi1, helios_ir.Op.Param, helios_ir.Rep.Tagged, 1, helios_ir.NoInputs)
    q2 := try gi1.AddImm(bi1, helios_ir.Op.Param, helios_ir.Rep.Tagged, 2, helios_ir.NoInputs)
    q3 := try gi1.AddImm(bi1, helios_ir.Op.Param, helios_ir.Rep.Tagged, 3, helios_ir.NoInputs)
    a1 := try gi1.AddImm(bi1, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 2, helios_ir.NoInputs)
    fs1 := try gi1.InternFrameState(0, 24, helios_ir.NoFrameState, helios_ir.NoReg, [q0, a1, helios_ir.NoNode, q1][..])
    ci1 := try gi1.AddImm(bi1, helios_ir.Op.CallFast, helios_ir.Rep.Tagged, call_imm, [q0, q1, q2, q3][..])
    try gi1.SetFlags(ci1, want_flags)
    try gi1.SetFrameState(ci1, fs1)
    _ = try gi1.SetTerminator(bi1, helios_ir.Op.Return, [ci1][..], no_blocks[..])
    art_shim := try helios_x64.CompileGraphPipelineWithWasm(a, mut gi1, &empty_ledger_w, opts_w, no_hints[..])

    var gi2 := helios_ir.Graph.New(a)
    bi2 := try gi2.AddBlock()
    p0 := try gi2.AddImm(bi2, helios_ir.Op.Param, helios_ir.Rep.Tagged, 0, helios_ir.NoInputs)
    p1 := try gi2.AddImm(bi2, helios_ir.Op.Param, helios_ir.Rep.Tagged, 1, helios_ir.NoInputs)
    p2 := try gi2.AddImm(bi2, helios_ir.Op.Param, helios_ir.Rep.Tagged, 2, helios_ir.NoInputs)
    p3 := try gi2.AddImm(bi2, helios_ir.Op.Param, helios_ir.Rep.Tagged, 3, helios_ir.NoInputs)
    a2 := try gi2.AddImm(bi2, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 2, helios_ir.NoInputs)
    fs2 := try gi2.InternFrameState(0, 24, helios_ir.NoFrameState, helios_ir.NoReg, [p0, a2, helios_ir.NoNode, p1][..])
    ci2 := try gi2.AddImm(bi2, helios_ir.Op.CallFast, helios_ir.Rep.Tagged, call_imm, [p0, p1, p2, p3][..])
    try gi2.SetFlags(ci2, want_flags)
    try gi2.SetFrameState(ci2, fs2)
    _ = try gi2.SetTerminator(bi2, helios_ir.Op.Return, [ci2][..], no_blocks[..])
    hints: [1]helios_x64.PipeWasmCallFast = [helios_x64.PipeWasmCallFast(
        ins_pc: 16,
        next_pc: 24,
        target_inst_id: 1,
        target_func_idx: 0,
        wasm_fn_index: 55,
        wasm_shape_id: 7,
        inst_shape_id: 8,
        inst_addr: 0x1000_0000,
        func_slot_addr: 0x1000_0100,
        dropped_addr: 0x1000_0200,
        native_calls_addr: 0x1000_0300,
        fast_calls_addr: 0x1000_0308,
        off_stack_limit: wasm_jit.OffVmStackLimit,
        off_trap_code: wasm_jit.OffVmTrapCode,
        param_count: 2,
        param_types: [helios_x64.PipeWasmValI32, helios_x64.PipeWasmValI32, 0, 0],
        ret_type: helios_x64.PipeWasmValI32,
    )]
    art_inline := try helios_x64.CompileGraphPipelineWithWasm(a, mut gi2, &empty_ledger_w, opts_w, hints[..])
    Assert(art_inline.code_len > art_shim.code_len)
    var inline_relocs := 0
    for r in art_inline.relocs {
        if r.kind == masm_x64.RelocKind.Abs64Cluster && r.arg == helios_x64.HeliosClusterWasmDirect {
            inline_relocs += 1
        }
    }
    Assert(inline_relocs == 1)
}
