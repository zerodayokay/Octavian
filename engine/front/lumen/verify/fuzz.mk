// Why: fuzzing mutated bytecode images ensures the verifier never panics and never accepts broken
// frames, tables, or operands.
//
// What: GenUnitSources, BytecodeHeapBytes, and FuzzBytecodeVerify.
//
// How: compiles a fixed suite of representative unit sources, applies byte mutations to serialized
// images, verifies decoded records, and double-checks accepted records against independent invariants.

import lumen
import prism
import spectrum.sem
import std.mem

// A sink that keeps each record, read back from its image, numbered from 1, and answers LV12's
// and LV14's questions about the records it holds.
view struct GenRecords {
    a: &Arena
    recs: List[lumen.CodeRecord]
}

impl lumen.RecordSink for GenRecords {
    Make(mut self, rec: &lumen.CodeRecord, body_id: u32): lumen.LumenError!u32 {
        img := try lumen.WriteImage(self.a, rec)
        try self.recs.Push(try lumen.ReadImage(self.a, img))
        return Trunc[u32](self.recs.Len())
    }
}

impl ChildCaptures for GenRecords {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        i := int(fn_index)
        if i < 1 || i > self.recs.Len() {
            return none
        }
        return some(self.recs.Items()[i - 1].captures.Items())
    }
}

// lumen/tests_gen.mk's UnitSources, copied (tests are not exported): keep the two lists equal.
const GenUnitSources: [50]str = [
    "var a = 1, b = a + 2 * 3; a = b - 1; a += 2; b++; --a;",
    "function f(x, y) { return x < y ? x : y } f(1, 2); f.call(null, 3, 4);",
    "function g(o) { o.p = o.q; o['r' + 1] = o[0]; delete o.p; return typeof o.r }",
    "function h(a, b) { var c = (a && b || !a) ?? b; c ||= 1; c &&= 2; c ??= 3; return c }",
    "function k() { let x = 1; const y = x + 1; { let z = y; x = z } return x }",
    "function l(n) { var s = 0; for (let i = 0; i < n; i++) { if (i % 2) continue; s += i } return s }",
    "function m(o) { var r = []; for (var k in o) r.push(k); for (const v of o) r.push(v); return r }",
    "function n(v) { switch (v) { case 1: return 'a'; case 2: case 3: return 'b'; default: return 'c' } }",
    "function p(v) { switch (v) { case 'x': v = 1; break; case f(): v = 2 } return v }",
    "function q() { try { a() } catch (e) { return e } finally { b() } }",
    "function r(n) { outer: for (;;) { for (const x of n) { if (x) break outer; continue outer } } }",
    "function s() { for (const x of y) { try { return x } finally { z() } } }",
    "function t(a) { do { a-- } while (a > 0); while (a < 3) a++; return a }",
    "function u() { var a = [1, , 3, ...b, 4]; var o = {x: 1, 'y': 2, [k]: 3, ...o2, m() {}, get g() { return 1 }, set g(v) {}}; return [a, o] }",
    "function v() { return `a${b}c${d}` + tag`x${y}z` }",
    "function w(o) { return o?.a?.[b]?.(c) ?? o.d?.e }",
    "function x(a = 1, {b, c: [d, ...e]} = {}, ...f) { return a + b + d + e.length + f.length }",
    "function y() { let [a, b = 2, , ...c] = z; ({p: a, q: b = 3, ...c} = z); [a, b] = [b, a]; return a }",
    "function z() { var x = 1; var f = function () { return x }; var g = () => this; return f() + g() }",
    "function aa() { let c = 0; return { inc: () => ++c, get: () => c } }",
    "function ab() { var fs = []; for (let i = 0; i < 3; i++) fs.push(() => i); return fs }",
    "function ac(o) { with (o) { x = y + 1; var z = x } return z }",
    "function ad() { return arguments.length + arguments[0] }",
    "function ae() { 'use strict'; return new Foo(1, ...bar) instanceof Foo && 'p' in this && /re/g.test(1n) }",
    "function af(o) { let a = 1; { let b = 2; with (o) { for (;;) { if (a + b) break; q = () => b } } } return a }",
    "function ag(n) { blk: { if (n) break blk; n = 1 } try { try { n() } finally { if (n) return 1 } } catch { n = 2 } return n }",
    "function ah(xs) { a: for (const x of xs) { for (const y of x) { try { if (y) continue a; break a } finally { f(y) } } } }",
    "function ai(v) { var r; switch (v) { case 1: { let t = 1; r = () => t; break } case 2: r = 2; default: r = 3 } return r }",
    "function aj(o) { 'x' in o; ~o; -o; +o; void o; o.a++; o[1]--; o.b += 2; o.c ??= 3; return delete o?.d }",
    "function f1() {} var g1 = function () {}; function f2() { return f1() + g1() }",
    "function ba(a, b) { const c = 1; debugger; if (a) c = 2; if (b) throw a ** b % c / 2 << 1 >> 2 >>> 3 & 4 | 5 ^ 6; return typeof zz }",
    "function bb(o, k) { let {} = o; let {[k]: a, 0: b, c = 1} = o; delete o[k]; delete o.p; return a + b + c }",
    "function bc(o) { with (g()) { typeof x; delete y; z = 1; w++ } return o?.m() + o?.[1]?.n() }",
    "function bd(xs) { for (const [a, b] of xs) { if (a) break; } let [c] = xs; return new F(...xs) + f(...xs) + c }",
    "function be() { let t = 0; const h = () => { t = 1; return t }; const o = {get a() { return 1 }, set a(v) {}, [k]() {}}; return h() + o.a + t }",
    "function bg(a, b) { h(q); let q = a - b; return new F(q) }",
    "var top = () => arguments; function bf(a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q, r, s, t, u, v, w, x, y, z) { delete a.b }",
    "function bh(a = 1, {b} = {}, ...c) { var d = a; let e = b; { let f = c; d = f } return a + b + c + d + e }",
    "function bi(a, b) { return [a == b, a != b, a !== b, a <= b, a >= b] }",
    "function bj([a, b] = [], c = a) { var a2 = a; for (let i = 0; i < c; i++) { let j = i; a2 += j } return a2 + b }",
    "var v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40; function bk(o) { delete o.fresh_name_after_many_atoms }",
    "function bl(o) { with (o) { arguments[0] = 1 } arguments.length; return () => arguments }",
    "1; if (x) { 2 } else { 3 } l: try { 4; break l } finally { 5 } do { 6 } while (0); switch (x) { case 1: 7 }",
    "function bm(v, o) { [o.a, o[v] = 1, ...o.r] = v; ({p: o.q, [v]: o.u = 2, ...o.s} = v); let {...t} = v; return t }",
    "function bn(a, b) { while (a && !b || b) { a-- } for (;;) { if (!(a || b)) break } return a ? b : !a }",
    "var p; p ||= function () {}; var q = {'s': function () {}, 1() {}, get [p]() { return 1 }}",
    "function bo(xs) { for (const x of xs) { try { if (x) continue; return x } finally { xs = 0 } } }",
    "function bp() { return (o) => { with (o) { return arguments } } }",
    "var fe = function bq(n) { return n ? bq(n - 1) : 0 }; let gl = 1; gl + 1; const gc = 2;",
    "function br() { x = 0; h(x); let x = 1; g = () => x }",
]

// The tables outside a record LV7 bounds: matches all generator-emitted Throw* message ids.
const GenLimits: Limits = Limits(intrinsics: 0, runtime_fns: 0, messages: lumen.MessageCount, module_vars: 0)

// The fixed heap under one input's arena: one unit source's parse, its records and their images, the mutant, and
// two verifiers' scratch: 512 KiB at most over all of one unit source's records (mem.Counting peak under `mk test`,
// 2026-11-25, development PC, provisional), and tests_fuzz.mk holds every unit source's records to it.
const BytecodeHeapBytes = 1 << 20

// The heap tried first: most inputs fit it, so only the heaviest pay for zeroing BytecodeHeapBytes per input.
const BytecodeSmallHeapBytes = 256 << 10

/// How one input of `bytecode`'s verifier half ended.
enum MutantEnd {
    /// The mutated image reads as no record (lumen.ReadImage refused it).
    Unreadable
    /// The verifier rejected the record.
    Rejected
    /// The verifier accepted the record, and it satisfies AcceptedInvariants.
    Accepted
}

/// Fuzz target body of the bytecode verifier fuzzer. Byte 0 picks one of the generator's
/// unit sources and byte 1 one of the records the generator makes from it; every further three bytes (offset high,
/// offset low, mask) XOR one byte of that record's trusted image. The mutant reads back as a record or is refused;
/// a record is accepted or rejected, never a panic; the verdict and the rejection do not depend on what the
/// verifier checked before; and an accepted record satisfies AcceptedInvariants.
export FuzzBytecodeVerify(data: []u8) {
    // A full small heap runs the input again on the large one.
    MutantOnHeap[BytecodeSmallHeapBytes](data) else {
        MutantOnHeap[BytecodeHeapBytes](data) else {
            // INVARIANT bytecode-fuzz-heap: a mutant is no larger than its record's image, and tests_fuzz.mk holds every unit source's records and their verification to this heap
            Panic("bytecode fuzz: an input ran out of the fixed heap")
        }
    }
}

// Runs VerifyMutant on `data` in an arena over a fixed heap of N bytes in this frame.
MutantOnHeap[const N: int](data: []u8): OutOfMemory!void {
    var scratch: [N]u8 = [0; N]
    fh := mem.FixedHeap.New(mut scratch[0..N])
    var a := try Arena.NewIn(fh.Alloc())
    defer a.Free()
    _ = try VerifyMutant(&a, data)
}

/// Runs one input of the verifier half (FuzzBytecodeVerify's format) in `a` and says how it ended. Fails only for
/// want of memory; a broken property panics.
VerifyMutant(a: &Arena, data: []u8): OutOfMemory!MutantEnd {
    g := try GenRecordsOf(a, MutantByte(data, 0) % GenUnitSources.Len())
    recs := g.recs.Items()
    rec := &recs[MutantByte(data, 1) % recs.Len()]
    img := lumen.WriteImage(a, rec) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            // INVARIANT bytecode-fuzz-gen: a record the generator made and ReadImage read back writes again
            _ { Panic("bytecode fuzz: a generated record did not write its image") }
        }
    }
    var mutant := try a.Slice[u8](img.Len())
    mutant.CopyFrom(img)
    if data.Len() > 2 {
        MutateImage(mutant, data[2..])
    }
    got := lumen.ReadImage(a, mutant[..]) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            _ { return MutantEnd.Unreadable }
        }
    }
    // One verifier checks the unmutated record first, so stale scratch from it would show as a different verdict.
    var used := Verifier.New(a)
    Verify(mut used, rec, &GenLimits, &g) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            // INVARIANT bytecode-fuzz-gen: the verifier accepts every generated record (tests_gen_verify.mk)
            Rejected { Panic("bytecode fuzz: the verifier rejected a generated record") }
        }
    }
    after := try VerdictOf(mut used, &got, &g)
    var fresh := Verifier.New(a)
    alone := try VerdictOf(mut fresh, &got, &g)
    // INVARIANT bytecode-fuzz-history: the verdict and the rejection depend on the record alone
    Assert(after.accepted == alone.accepted && after.rule == alone.rule && after.pc == alone.pc)
    if !alone.accepted {
        return MutantEnd.Rejected
    }
    // INVARIANT VERIFIER-ACCEPTED: what the verifier accepts is what Ray relies on.
    Assert(try AcceptedInvariants(a, &got))
    return MutantEnd.Accepted
}

// The records the generator makes from unit source `i`, each read back from its image (GenRecords).
GenRecordsOf(a: &Arena, i: int): OutOfMemory!GenRecords from a {
    unit := prism.ParseScript(a, "fuzz.js", GenUnitSources[i], prism.ParseOptions.Default()) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            // INVARIANT bytecode-fuzz-gen: every unit source parses (tests_gen_verify.mk)
            _ { Panic("bytecode fuzz: a unit source did not parse") }
        }
    }
    var g := GenRecords(a: a, recs: List[lumen.CodeRecord].New(a))
    _ = lumen.GenerateScript(a, &unit, mut g) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            // INVARIANT bytecode-fuzz-gen: the generator compiles every unit source (tests_gen_verify.mk)
            _ { Panic("bytecode fuzz: a unit source did not compile") }
        }
    }
    return g
}

// Byte `i` of `data` as an index, 0 past its end.
MutantByte(data: []u8, i: int): int {
    return if i < data.Len() { int(data[i]) } else { 0 }
}

// XORs one byte of `img` per three bytes of `ops`: a 16-bit offset, taken modulo the image's length, then a mask.
MutateImage(img: mut []u8, ops: []u8) {
    var k := 0
    for k + 3 <= ops.Len() {
        at := ((int(ops[k]) << 8) | int(ops[k + 1])) % img.Len()
        img[at] ^= ops[k + 2]
        k += 3
    }
}

// The verifier's verdict on one record: accepted, or the rule and offset it was rejected for.
struct MutantVerdict {
    accepted: bool
    rule: Rule
    pc: u32
}

// Verifies `rec` with `v` and gives the verdict; fails only for want of memory.
VerdictOf(v: mut Verifier, rec: &lumen.CodeRecord, g: &GenRecords): OutOfMemory!MutantVerdict {
    Verify(v, rec, &GenLimits, g) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            Rejected {
                r := v.LastRejection()
                return MutantVerdict(accepted: false, rule: r.rule, pc: r.pc)
            }
        }
    }
    return MutantVerdict(accepted: true, rule: Rule.HeaderBounds, pc: 0)
}

/// What a record the verifier accepted satisfies, checked again without the verifier's code, since Ray reads the
/// frame and the tables on it unchecked: the code decodes instruction by instruction from 0 to its
/// end; every register and register run lies inside the frame of 1 + A + R registers; every constant and slot
/// operand inside its table; every jump target and handler offset on an instruction start; and it disassembles.
AcceptedInvariants(a: &Arena, rec: &lumen.CodeRecord): OutOfMemory!bool {
    code := rec.code.Items()
    n := code.Len()
    frame := 1 + i64(rec.param_count) + i64(rec.reg_count)
    var starts := try a.Slice[bool](n)
    starts.Fill(false)
    var targets := List[i64].New(a)
    var pc := 0
    for pc < n {
        ins := lumen.DecodeInstruction(code, Trunc[u32](pc)) else {
            return false
        }
        starts[pc] = true
        for i in 0..int(ins.operand_count) {
            o := ins.operands[i]
            ok := match o.kind {
                sem.OperandKind.Reg { o.val >= 0 && o.val < frame }
                sem.OperandKind.RegRun { o.val >= 0 && o.val + i64(o.count) <= frame }
                sem.OperandKind.Const { o.val >= 0 && o.val < i64(rec.consts.Len()) }
                sem.OperandKind.Slot { o.val >= 0 && o.val < i64(rec.slots.Len()) }
                _ { true }
            }
            if !ok {
                return false
            }
            if o.kind == sem.OperandKind.Jump {
                try targets.Push(i64(pc) + o.val)
            }
        }
        pc += int(ins.len)
    }
    for h in rec.handlers.Items() {
        try targets.Push(i64(h.start_pc))
        try targets.Push(i64(h.handler_pc))
    }
    for t in targets.Items() {
        if t < 0 || t >= i64(n) || !starts[int(t)] {
            return false
        }
    }
    _ = Disassemble(a, rec) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            _ { return false }
        }
    }
    return pc == n
}
