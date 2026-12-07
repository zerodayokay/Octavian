// Linear pre-scan of Wasm function bytecode for minimal SSA modified-locals discovery
// and immediate skipping over unreachable bytecode tails.

import oct_front.wasm

// Skips the immediate bytes of a `memarg` without module lookup (used by pre-scan and dead-code skip).
SkipMemArg(r: mut wasm.BinaryReader): WasmIrError!void {
    align_raw := r.ReadU32() else e { fail DecodeErr(e) }
    if (align_raw & 0x40) != 0 {
        _ = r.ReadU32() else e { fail DecodeErr(e) }
    }
    _ = r.ReadU32() else e { fail DecodeErr(e) }
}

// Skips all immediate bytes following opcode `op` for any WebAssembly Core 2.0 + Tail-Call + SIMD128 instruction.
SkipInstructionImmediates(r: mut wasm.BinaryReader, op: u8): WasmIrError!void {
    if op == wasm.OpBlock || op == wasm.OpLoop || op == wasm.OpIf {
        _ = r.ReadBlockType(true) else e { fail DecodeErr(e) }
        return
    }
    if op == wasm.OpBr || op == wasm.OpBrIf || op == wasm.OpCall || op == wasm.OpReturnCall ||
        op == wasm.OpLocalGet || op == wasm.OpLocalSet || op == wasm.OpLocalTee ||
        op == wasm.OpGlobalGet || op == wasm.OpGlobalSet ||
        op == wasm.OpTableGet || op == wasm.OpTableSet ||
        op == wasm.OpMemorySize || op == wasm.OpMemoryGrow || op == wasm.OpRefFunc {
        _ = r.ReadU32() else e { fail DecodeErr(e) }
        return
    }
    if op == wasm.OpCallIndirect || op == wasm.OpReturnCallIndirect {
        _ = r.ReadU32() else e { fail DecodeErr(e) }
        _ = r.ReadU32() else e { fail DecodeErr(e) }
        return
    }
    if op == wasm.OpBrTable {
        cnt := r.ReadU32() else e { fail DecodeErr(e) }
        if cnt > wasm.MaxBrTableTargets {
            fail WasmIrError(kind: WasmIrErrorKind.Limit, block: NoBlock, inst: NoInst, message: "br_table target count exceeds limit")
        }
        for _ in 0..int(cnt) + 1 {
            _ = r.ReadU32() else e { fail DecodeErr(e) }
        }
        return
    }
    if op == wasm.OpSelectTyped {
        cnt := r.ReadU32() else e { fail DecodeErr(e) }
        for _ in 0..int(cnt) {
            _ = r.ReadValType(true) else e { fail DecodeErr(e) }
        }
        return
    }
    if op >= wasm.OpI32Load && op <= wasm.OpI64Store32 {
        try SkipMemArg(r)
        return
    }
    if op == wasm.OpI32Const {
        _ = r.ReadI32() else e { fail DecodeErr(e) }
        return
    }
    if op == wasm.OpI64Const {
        _ = r.ReadI64() else e { fail DecodeErr(e) }
        return
    }
    if op == wasm.OpF32Const {
        _ = r.ReadF32Bits() else e { fail DecodeErr(e) }
        return
    }
    if op == wasm.OpF64Const {
        _ = r.ReadF64Bits() else e { fail DecodeErr(e) }
        return
    }
    if op == wasm.OpRefNull {
        _ = r.ReadRefType() else e { fail DecodeErr(e) }
        return
    }
    if op == wasm.OpPrefixFc {
        sub := r.ReadU32() else e { fail DecodeErr(e) }
        if sub == wasm.FcMemoryInit || sub == wasm.FcMemoryCopy || sub == wasm.FcTableInit || sub == wasm.FcTableCopy {
            _ = r.ReadU32() else e { fail DecodeErr(e) }
            _ = r.ReadU32() else e { fail DecodeErr(e) }
        } else if sub == wasm.FcDataDrop || sub == wasm.FcMemoryFill || sub == wasm.FcElemDrop ||
            sub == wasm.FcTableGrow || sub == wasm.FcTableSize || sub == wasm.FcTableFill {
            _ = r.ReadU32() else e { fail DecodeErr(e) }
        } else if sub > wasm.FcTableFill {
            fail WasmIrError(kind: WasmIrErrorKind.Decode, block: NoBlock, inst: NoInst, message: "illegal 0xFC sub-opcode")
        }
        return
    }
    if op == wasm.OpPrefixFd {
        sub := r.ReadU32() else e { fail DecodeErr(e) }
        if sub > 255 {
            fail WasmIrError(kind: WasmIrErrorKind.Decode, block: NoBlock, inst: NoInst, message: "illegal 0xFD SIMD sub-opcode")
        }
        if sub <= 11 || sub == wasm.SimdV128Load32Zero || sub == wasm.SimdV128Load64Zero {
            try SkipMemArg(r)
            return
        }
        if sub == wasm.SimdV128Const || sub == wasm.SimdI8x16Shuffle {
            _ = r.ReadV128() else e { fail DecodeErr(e) }
            return
        }
        if sub >= wasm.SimdI8x16ExtractLaneS && sub <= wasm.SimdF64x2ReplaceLane {
            _ = r.ReadByte() else e { fail DecodeErr(e) }
            return
        }
        if sub >= wasm.SimdV128Load8Lane && sub <= wasm.SimdV128Store64Lane {
            try SkipMemArg(r)
            _ = r.ReadByte() else e { fail DecodeErr(e) }
            return
        }
        return
    }
}

// Pre-scan frame tracking raw local-write slice boundaries for one structured block/loop/if.
struct ScanFrame {
    range_idx: u32
    raw_start: int
}

// Single linear pre-scan of `code` recording deduplicated modified local indices for every
// `block`, `loop`, and `if` header, enabling minimal SSA construction with zero redundant phis.
ScanModifiedLocals(
    a: &Arena,
    code: []u8,
    num_locals: u32,
): WasmIrError!(ranges: List[CtrlModRange], pool: List[u32]) from a {
    var ranges := List[CtrlModRange].New(a)
    var pool := List[u32].New(a)
    var raw_writes := List[u32].New(a)
    var stack := List[ScanFrame].New(a)
    nloc := Cast[int](num_locals)
    var seen_gen := a.Slice[u32](nloc) else { fail WasmIrError.Oom() }
    var stamp: u32 = 0

    var r := wasm.BinaryReader.New(code, 0)
    // Depth 0 is the function root frame (does not need a merge-block local list).
    var depth: int = 1
    for !r.IsEof() {
        op_pc := Trunc[u32](r.pos)
        op := r.ReadByte() else e { fail DecodeErr(e) }
        if op == wasm.OpBlock || op == wasm.OpLoop || op == wasm.OpIf {
            _ = r.ReadBlockType(true) else e { fail DecodeErr(e) }
            ridx := Trunc[u32](ranges.Len())
            ranges.Push(CtrlModRange(pc: op_pc, off: 0, len: 0)) else { fail WasmIrError.Oom() }
            stack.Push(ScanFrame(range_idx: ridx, raw_start: raw_writes.Len())) else { fail WasmIrError.Oom() }
            depth += 1
            if depth > wasm.MaxNestingDepth + 2 {
                fail WasmIrError(kind: WasmIrErrorKind.Limit, block: NoBlock, inst: NoInst, message: "control nesting depth exceeded")
            }
            continue
        }
        if op == wasm.OpEnd {
            depth -= 1
            if stack.Len() > 0 {
                sf := stack.Pop() else {
                    fail WasmIrError(kind: WasmIrErrorKind.MalformedIr, block: NoBlock, inst: NoInst, message: "scan stack underflow")
                }
                raw_end := raw_writes.Len()
                if raw_end > sf.raw_start && nloc > 0 {
                    stamp +%= 1
                    if stamp == 0 {
                        for k in 0..nloc {
                            seen_gen[k] = 0
                        }
                        stamp = 1
                    }
                    pool_off := Trunc[u32](pool.Len())
                    for k in sf.raw_start..raw_end {
                        lidx := raw_writes[k]
                        li := Cast[int](lidx)
                        if li < nloc && seen_gen[li] != stamp {
                            seen_gen[li] = stamp
                            pool.Push(lidx) else { fail WasmIrError.Oom() }
                        }
                    }
                    ri := Cast[int](sf.range_idx)
                    ranges[ri].off = pool_off
                    ranges[ri].len = Trunc[u32](pool.Len()) - pool_off
                }
            }
            if depth <= 0 {
                break
            }
            continue
        }
        if op == wasm.OpLocalSet || op == wasm.OpLocalTee {
            lidx := r.ReadU32() else e { fail DecodeErr(e) }
            if lidx < num_locals {
                raw_writes.Push(lidx) else { fail WasmIrError.Oom() }
            }
            continue
        }
        try SkipInstructionImmediates(mut r, op)
    }
    return (ranges: ranges, pool: pool)
}
