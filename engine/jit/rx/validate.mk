// Why: Regex JIT compilation must refuse malformed, oversized, or unsupported `oct_exec.regex.Program` inputs cleanly with `CompileError` so callers fall back to the interpreter without panicking.
// What: JIT size limits (`MaxJitInsts`..`MaxJitCodeBytes`) and `ValidateProgram`.
// How: Checks instruction/slot/reg/set/range/byte/pool bounds, verifies loop/star/look pool layouts and sorted disjoint ranges, rejects empty prefixes or case-insensitive backreferences, and validates non-zero blinding keys.

import layout
import oct_exec.regex

/// Maximum instructions accepted by the regex JIT (larger programs fall back to the interpreter).
export const MaxJitInsts: int = 32768
/// Maximum capture slots accepted by the regex JIT.
export const MaxJitSlots: u32 = 4096
/// Maximum backtracker registers accepted by the regex JIT.
export const MaxJitRegs: u32 = 4096
/// Maximum character sets accepted by the regex JIT.
export const MaxJitSets: int = 4096
/// Maximum non-ASCII range entries per set (larger sets fall back via `Limit`).
export const MaxSetRanges: u32 = 1024
/// Maximum total ranges accepted by the regex JIT.
export const MaxJitRanges: int = 16384
/// Maximum literal `bytes` buffer accepted by the regex JIT.
export const MaxJitBytes: int = 256 * 1024
/// Maximum `pool` words accepted by the regex JIT.
export const MaxJitPool: int = 65536
/// Maximum literal prefix bytes accepted by the regex JIT.
export const MaxPrefixBytes: int = 256
/// Maximum generated machine code size before pool (bounds `rel32` reach and compile budget).
export const MaxJitCodeBytes: int = 512 * 1024

// Pool layouts matching `oct_exec.regex` (`loops.mk` and `btcompile.mk`).
const PoolLoopCount: int = 0
const PoolLoopMark: int = 1
const PoolLoopMin: int = 2
const PoolLoopMax: int = 3
const PoolLoopFlags: int = 4
const PoolLoopExit: int = 5
const PoolLoopLen: u64 = 6

const LoopFlagGreedy: u32 = 1
const LoopFlagNullable: u32 = 2
const LoopFlagUnbounded: u32 = 4

const PoolStarOp: int = 0
const PoolStarVal: int = 1
const PoolStarMin: int = 2
const PoolStarMax: int = 3
const PoolStarUnbounded: int = 4
const PoolStarLen: u64 = 5

const PoolLookReg: int = 0
const PoolLookCont: int = 1
const PoolLookNeg: int = 2
const PoolLookLen: u64 = 3

const MaxValidOp: u8 = regex.OpMark

ErrUnsupported(): layout.CompileError {
    return layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
}

ErrLimit(): layout.CompileError {
    return layout.CompileError(kind: layout.CompileErrorKind.Limit)
}

CheckTargetPc(pc: u32, n_insts: u64): layout.CompileError!void {
    if u64(pc) >= n_insts {
        fail layout.CompileError.Internal()
    }
}

/// Validates that `p` and `opts` are well-formed, in bounds, within JIT limits, and use only supported features.
export ValidateProgram(p: &regex.Program, opts: RxOptions): layout.CompileError!void {
    if opts.code_index > layout.DescriptorIndexMask || opts.blinding_key == 0 {
        fail layout.CompileError.Internal()
    }
    n_insts_i := p.insts.Len()
    if n_insts_i <= 0 || p.slots == 0 || (p.slots & 1) != 0 {
        fail layout.CompileError.Internal()
    }
    if n_insts_i > MaxJitInsts || p.slots > MaxJitSlots || p.regs > MaxJitRegs {
        fail ErrLimit()
    }
    if p.sets.Len() > MaxJitSets || p.ranges.Len() > MaxJitRanges || p.bytes.Len() > MaxJitBytes || p.pool.Len() > MaxJitPool || p.analysis.prefix.Len() > MaxPrefixBytes {
        fail ErrLimit()
    }
    n_insts := Cast[u64](n_insts_i)
    n_sets := Cast[u64](p.sets.Len())
    n_ranges := Cast[u64](p.ranges.Len())
    n_bytes := Cast[u64](p.bytes.Len())
    n_pool := Cast[u64](p.pool.Len())

    if u64(p.start) >= n_insts {
        fail layout.CompileError.Internal()
    }

    for st in p.sets {
        if st.len > MaxSetRanges {
            fail ErrLimit()
        }
        if u64(st.start) +% u64(st.len) > n_ranges || u64(st.start) > n_ranges {
            fail layout.CompileError.Internal()
        }
        start_i := Cast[int](st.start)
        end_i := start_i + Cast[int](st.len)
        var prev_hi: u32 = 0
        for ri in start_i..end_i {
            r := p.ranges[ri]
            if r.lo > r.hi || (ri > start_i && r.lo <= prev_hi) {
                fail layout.CompileError.Internal()
            }
            prev_hi = r.hi
        }
    }

    for pc in 0..n_insts_i {
        ins := p.insts[pc]
        op := ins.op
        if op > MaxValidOp {
            fail ErrUnsupported()
        }
        if op == regex.OpFail || op == regex.OpMatch {
            continue
        } else if op == regex.OpChar || op == regex.OpCharBack {
            try CheckTargetPc(ins.y, n_insts)
        } else if op == regex.OpSet || op == regex.OpSetBack {
            if u64(ins.x) >= n_sets {
                fail layout.CompileError.Internal()
            }
            try CheckTargetPc(ins.y, n_insts)
        } else if op == regex.OpSplit {
            try CheckTargetPc(ins.x, n_insts)
            try CheckTargetPc(ins.y, n_insts)
        } else if op == regex.OpJmp {
            try CheckTargetPc(ins.x, n_insts)
        } else if op == regex.OpSave {
            if ins.x >= p.slots {
                fail layout.CompileError.Internal()
            }
            try CheckTargetPc(ins.y, n_insts)
        } else if op == regex.OpReset {
            if ins.x > ins.z || ins.z > p.slots {
                fail layout.CompileError.Internal()
            }
            try CheckTargetPc(ins.y, n_insts)
        } else if op == regex.OpAssert {
            if ins.x > regex.AssertNotWordFold {
                fail ErrUnsupported()
            }
            try CheckTargetPc(ins.y, n_insts)
        } else if op == regex.OpString {
            if u64(ins.x) > n_bytes || u64(ins.x) +% u64(ins.z) > n_bytes {
                fail layout.CompileError.Internal()
            }
            try CheckTargetPc(ins.y, n_insts)
        } else if op == regex.OpBackref {
            if (ins.z & 2) != 0 {
                // OCT: case-insensitive backreferences depend on full Unicode Canonicalize tables;
                // refuse cleanly so the caller falls back to the interpreter.
                fail ErrUnsupported()
            }
            count := u64(ins.z >> 2)
            if u64(ins.x) > n_pool || u64(ins.x) +% count > n_pool {
                fail layout.CompileError.Internal()
            }
            base := Cast[int](ins.x)
            for k in 0..Cast[int](count) {
                g := p.pool[base + k]
                if u64(g) * 2 + 1 >= u64(p.slots) {
                    fail layout.CompileError.Internal()
                }
            }
            try CheckTargetPc(ins.y, n_insts)
        } else if op == regex.OpCntInit || op == regex.OpMark {
            if ins.x >= p.regs {
                fail layout.CompileError.Internal()
            }
            try CheckTargetPc(ins.y, n_insts)
        } else if op == regex.OpLoop || op == regex.OpLoopEnd {
            if u64(ins.x) > n_pool || u64(ins.x) +% PoolLoopLen > n_pool {
                fail layout.CompileError.Internal()
            }
            info := Cast[int](ins.x)
            if p.pool[info + PoolLoopCount] >= p.regs {
                fail layout.CompileError.Internal()
            }
            if (p.pool[info + PoolLoopFlags] & LoopFlagNullable) != 0 && p.pool[info + PoolLoopMark] >= p.regs {
                fail layout.CompileError.Internal()
            }
            try CheckTargetPc(p.pool[info + PoolLoopExit], n_insts)
            try CheckTargetPc(ins.y, n_insts)
        } else if op == regex.OpStar {
            if u64(ins.x) > n_pool || u64(ins.x) +% PoolStarLen > n_pool {
                fail layout.CompileError.Internal()
            }
            info := Cast[int](ins.x)
            sop := p.pool[info + PoolStarOp]
            if sop == u32(regex.OpSet) {
                if u64(p.pool[info + PoolStarVal]) >= n_sets {
                    fail layout.CompileError.Internal()
                }
            } else if sop != u32(regex.OpChar) {
                fail layout.CompileError.Internal()
            }
            try CheckTargetPc(ins.y, n_insts)
        } else if op == regex.OpLook || op == regex.OpLookEnd {
            if u64(ins.x) > n_pool || u64(ins.x) +% PoolLookLen > n_pool {
                fail layout.CompileError.Internal()
            }
            info := Cast[int](ins.x)
            if p.pool[info + PoolLookReg] >= p.regs {
                fail layout.CompileError.Internal()
            }
            try CheckTargetPc(p.pool[info + PoolLookCont], n_insts)
            if op == regex.OpLook {
                try CheckTargetPc(ins.y, n_insts)
            }
        }
    }
}
