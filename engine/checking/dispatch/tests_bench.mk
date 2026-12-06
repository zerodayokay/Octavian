// Why: Ray dispatch shapes need repeatable microbenchmarks over straight-line bytecode.
// What: testing.Bench blocks comparing S, T4, T4p, and T6 dispatch shapes on LdConst/Mov and int32 Add.
// How: hand-encodes straight-line bytecode into fixed stack buffers and runs each shape via ShapeLoop.

import oct_exec.ray
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.tuning
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import std.testing

// Measured instructions per run, and runs per repetition: 4096 * 2442 = 10_002_432 bytecodes.
const BenchOps: int = 4096
const BenchRuns: int = 2442

// The registers a bench frame has.
const BenchRegs: u16 = 8

// The largest bench code: BenchOps Adds of 5 bytes, two LdInts and a Return.
const BenchCodeBytes: int = 5 * BenchOps + 8

// The simple ops E- counts: LdConst and Mov in pairs, and int32 Add.
enum BenchKind {
    Moves
    Add
}

// Appends narrow instruction `op` with operand bytes `operands` at `at` in `buf` ('s narrow form: the opcode,
// then one byte per operand in its Row's order); the offset after it.
Put(buf: mut [BenchCodeBytes]u8, at: int, op: ops.Op, operands: []u8): int {
    buf[at] = ops.OpCode(op)
    for i in 0..operands.Len() {
        buf[at + 1 + i] = operands[i]
    }
    return at + 1 + operands.Len()
}

// Encodes `kind`'s frame into `buf`; its length. Moves: BenchOps / 2 pairs of `LdConst r5, k0; Mov r6, r5`, then
// `Return r6` (1.25). Add: `LdInt r3, 0; LdInt r4, 1`, BenchOps `Add r3, r3, r4, f0`, then `Return r3` (BenchOps).
BenchCode(kind: BenchKind, buf: mut [BenchCodeBytes]u8): int {
    var at: int = 0
    match kind {
        BenchKind.Moves {
            for _ in 0..BenchOps / 2 {
                at = Put(buf, at, ops.Op.LdConst, [u8(5), 0][..])
                at = Put(buf, at, ops.Op.Mov, [u8(6), 5][..])
            }
            at = Put(buf, at, ops.Op.Return, [u8(6)][..])
        }
        BenchKind.Add {
            at = Put(buf, at, ops.Op.LdInt, [u8(3), 0][..])
            at = Put(buf, at, ops.Op.LdInt, [u8(4), 1][..])
            for _ in 0..BenchOps {
                at = Put(buf, at, ops.Op.Add, [u8(3), 3, 4, 0][..])
            }
            at = Put(buf, at, ops.Op.Return, [u8(3)][..])
        }
    }
    return at
}

// A constants' section of one constant, the double 1.25 (oct_front.lumen's image.mk: the u64 payload at 0, the tag
// at 28).
BenchConsts(): [lumen.ImageConstBytes]u8 {
    var out: [lumen.ImageConstBytes]u8 = [0; lumen.ImageConstBytes]
    bits := f64.Bits(1.25)
    for i in 0..8 {
        out[i] = Trunc[u8](bits >> Trunc[u64](8 * i))
    }
    out[28] = lumen.ConstTagToU8(lumen.ConstTag.Double)
    return out
}

// Runs `code` once in a fresh frame of BenchRegs registers with frame loop `run`; its result, EXC when the push
// throws. The frame is popped after.
RunCode(run: ray.FrameLoop, h: mut roots.Heap, vs: mut stack.VmStack, consts: []u8, code: []u8): word.Value {
    fp := h.Cx().vm_sp
    f := runtime.CallFrame(
        fn_index: 0,
        arity: 0,
        regs: BenchRegs,
        argc: 0,
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: 0,
    )
    if runtime.PushFrame(h, vs, &f) != word.Undefined {
        return word.Exc
    }
    runtime.Prologue(vs, fp, 0, BenchRegs, 0)
    var thrown: u32 = 0
    res := run(h, vs, fp, consts, code, 0, mut thrown)
    _ = runtime.PopFrame(h.CxMut(), &*vs, fp)
    return res
}

// One repetition of `kind` in shape `id`: BenchRuns runs of its frame, each checked against its value.
BenchOnce(id: int, kind: BenchKind) {
    var buf: [BenchCodeBytes]u8 = [0; BenchCodeBytes]
    len := BenchCode(kind, mut buf)
    consts := BenchConsts()
    want := match kind {
        BenchKind.Moves { word.Box(1.25) }
        BenchKind.Add { word.BoxInt32(Trunc[i32](BenchOps)) }
    }
    // INVARIANT TEST-BENCH-SHAPE: the bench blocks pass only oct_front.tuning's Dispatch ids, each of which has a loop.
    run := ShapeLoop(id).Must()
    // INVARIANT TEST-BENCH-STACK: the default VmStack reservation is what every dispatch test reserves.
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    // INVARIANT TEST-BENCH-BLOCK: an unpublished block commits one page, as every agent-block test does.
    var c_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    pk_c := c.AgentPoke()
    // INVARIANT TEST-BENCH-LIMITS: the views pair their Cx and their token, so the start is never refused.
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    var h := roots.Heap.Of(mut c)
    for _ in 0..BenchRuns {
        // INVARIANT TEST-BENCH-VALUE: BenchCode's straight-line code answers `want` in every shape (the X9 tests).
        Assert(RunCode(run, mut h, mut vs, consts[..], buf[0..len]) == want)
    }
    vs.Release()
}

BenchSMoves(n: int) {
    for _ in 0..n {
        BenchOnce(tuning.DispatchS, BenchKind.Moves)
    }
}

BenchSAdd(n: int) {
    for _ in 0..n {
        BenchOnce(tuning.DispatchS, BenchKind.Add)
    }
}

BenchT4Moves(n: int) {
    for _ in 0..n {
        BenchOnce(tuning.DispatchT4, BenchKind.Moves)
    }
}

BenchT4Add(n: int) {
    for _ in 0..n {
        BenchOnce(tuning.DispatchT4, BenchKind.Add)
    }
}

BenchT4pMoves(n: int) {
    for _ in 0..n {
        BenchOnce(tuning.DispatchT4p, BenchKind.Moves)
    }
}

BenchT4pAdd(n: int) {
    for _ in 0..n {
        BenchOnce(tuning.DispatchT4p, BenchKind.Add)
    }
}

BenchT6Moves(n: int) {
    for _ in 0..n {
        BenchOnce(tuning.DispatchT6, BenchKind.Moves)
    }
}

BenchT6Add(n: int) {
    for _ in 0..n {
        BenchOnce(tuning.DispatchT6, BenchKind.Add)
    }
}

test "E-L1-1 bench: S LdConst and Mov, 10^7 bytecodes" {
    testing.Bench(BenchSMoves)
}

test "E-L1-1 bench: S int32 Add, 10^7 bytecodes" {
    testing.Bench(BenchSAdd)
}

test "E-L1-1 bench: T4 LdConst and Mov, 10^7 bytecodes" {
    testing.Bench(BenchT4Moves)
}

test "E-L1-1 bench: T4 int32 Add, 10^7 bytecodes" {
    testing.Bench(BenchT4Add)
}

test "E-L1-1 bench: T4p LdConst and Mov, 10^7 bytecodes" {
    testing.Bench(BenchT4pMoves)
}

test "E-L1-1 bench: T4p int32 Add, 10^7 bytecodes" {
    testing.Bench(BenchT4pAdd)
}

test "E-L1-1 bench: T6 LdConst and Mov, 10^7 bytecodes" {
    testing.Bench(BenchT6Moves)
}

test "E-L1-1 bench: T6 int32 Add, 10^7 bytecodes" {
    testing.Bench(BenchT6Add)
}
