// Why: Defines the public API, ABI contracts, `MatchState`/`StackEntry` trusted-space memory layout, blinding options, and UTF-16 capture conversion for the x86-64 regex JIT.
// What: `Layer`, `Abi`, `MatchResult`, `StackEntry`, `MatchState`, `DefaultBlindingKey`, `RxOptions`, `CompiledRegex`, `LocOfPos`, and `ConvertCaptures`.
// How: Encodes string positions as integer `Loc` offsets (`(byte << 1) | odd`) inside a 112-byte `MatchState` so GC relocations never invalidate state across yields, and maps capture slots back to UTF-16 indices on match.

// oct_jit.rx: the x86-64 Regex JIT compiler.

// Compiles eligible `oct_exec.regex.Program` bytecode/automaton programs to position-independent x86-64 machine
// code for both Win64 and SysV ABIs through its own call-free emitter (`RxEmitter`) over `masm_x64.Enc`.
// Compiled code is a non-collecting leaf (J41): it emits zero `call` instructions, keeps its backtrack stack and
// capture/register values in trusted-space `MatchState` buffers as integer offsets (`Loc`), enforces step-limit
// budgets and `poll_ptr` interrupt checks, and exits cleanly with `MatchResult` (`Match`, `NoMatch`, `Budget`,
// `Interrupted`, `StackFull`).

import layout
import oct_exec.regex
import oct_object.string
import oct_platform.cpu
import masm_x64
import std.simd

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + regex.Layer() + masm_x64.Layer() + layout.Layer() + cpu.Layer() + string.Layer()
}

/// Target calling convention for compiled regex entry points (Win64 or SysV AMD64).
export enum Abi: u8 {
    /// Windows x64 (`rcx`, `rdx`, `r8`, `r9`; saves `rbx`, `rbp`, `rdi`, `rsi`, `r12`..`r15`).
    Win64
    /// System V AMD64 (`rdi`, `rsi`, `rdx`, `rcx`; saves `rbx`, `rbp`, `r12`..`r15`).
    SysV
}

/// Status returned in `eax` by compiled regex code.
export enum MatchResult: u32 {
    /// Pattern matched; capture `Loc` offsets are stored in `vals[0..nslots]`.
    Match = 0
    /// No match from the start position.
    NoMatch = 1
    /// Step budget exhausted; caller checks `regex_step_limit` or polls and resumes with `resume = 1`.
    Budget = 2
    /// Host interrupt/termination word (`*poll_ptr != 0`) observed; caller polls and resumes with `resume = 1`.
    Interrupted = 3
    /// Backtrack stack full; caller grows `stack_ptr`/`stack_cap` and resumes with `resume = 1`.
    StackFull = 4
}

/// One frame of the regex backtrack stack (16 bytes, matching `oct_exec.regex` Entry layout).
export struct StackEntry {
    /// Kind in bits 2..0 (`0=Choice`, `1=Restore`, `2=Look`, `3=Give`), target `pc` in bits 31..3.
    export op: u32
    /// Value index (for `Restore`), pool offset (for `Look`), or remaining units (for `Give`).
    export idx: u32
    /// Saved `Loc` position or restored value (`NoLoc` when unset).
    export loc: u64
}

/// Trusted-space match-state block passed as arg 3 (`r9` Win64 / `rcx` SysV) to compiled regex code (the engine specification 9, J41).
/// Contains only integer offsets and pointers to trusted-space buffers (never GC-managed addresses).
export struct MatchState {
    /// Base address of the `[]StackEntry` backtrack stack buffer.
    export stack_ptr: u64
    /// Current stack height in `StackEntry` elements.
    export stack_top: u64
    /// Capacity of the backtrack stack buffer in `StackEntry` elements.
    export stack_cap: u64
    /// Base address of the `[]u64` values buffer (`nslots + nregs` entries).
    export vals_ptr: u64
    /// Length of the `vals` buffer (`nslots + nregs`).
    export vals_len: u64
    /// Address of the `u32` `TERM`/interrupt word (e.g. `&cx.interrupt`), or `0` when polling only via budget.
    export poll_ptr: u64
    /// Remaining step budget for this call slice (decremented per step, written back on every return).
    export budget: i64
    /// Current attempt's start `Loc` (`(byte << 1) | odd`).
    export start_loc: u64
    /// Saved `Loc` across `Budget`, `Interrupted`, or `StackFull` yields.
    export resume_loc: u64
    /// Units consumed so far when an `OpStar` yields mid-loop or on `StackFull`.
    export star_n: u64
    /// Current byte index during `PhaseRequired` / `PhasePrefix` prefilter scans.
    export scan_at: u64
    /// Instruction index to resume at when `resume != 0` and `phase == 0`.
    export resume_pc: u32
    /// Nonzero when resuming after `Budget`, `Interrupted`, or `StackFull`; zero on initial entry.
    export resume: u32
    /// Execution phase: `0` = bytecode execution, `1` = `PhaseRequired`, `2` = `PhasePrefix`.
    export phase: u32
    /// Nonzero when resuming inside `OpStar`.
    export star_live: u32
    /// Nonzero for sticky (`y` flag) searches.
    export sticky: u32
    /// Alignment padding to keep the struct size a multiple of 8 bytes.
    pad: u32
}

/// Non-zero default blinding key used by convenience constructors (`Default`, `ForFeatures`) in tests;
/// production installs pass a per-code-object key derived from cluster entropy (the engine specification 11.1, SX15).
export const DefaultBlindingKey: u64 = 0x517C_C1B7_2722_0A95

/// Compilation options for `Compile`.
export struct RxOptions {
    /// Target ABI (`Win64` or `SysV`).
    export abi: Abi
    /// CPU feature set (SSE2 baseline or AVX2 `v3` for 256-bit SIMD prefilters).
    export features: cpu.FeatureSet
    /// Code-object table index baked into the `FrameKindRegex` descriptor (relocatable via `Imm32CodeObject`).
    export code_index: u32
    /// Emit `endbr64` landing pads at the entry point and all indirect jump-table targets when IBT/CET is enabled.
    export ibt: bool
    /// Per-code-object secret key for SX15 constant blinding of 4- and 8-byte script constants (must be non-zero).
    export blinding_key: u64
}

/// Default compilation options for `abi` with baseline SSE2 features, code index 0, and `DefaultBlindingKey`.
export RxOptions.Default(abi: Abi): RxOptions {
    return RxOptions(abi: abi, features: cpu.FeatureSet.Baseline, code_index: 0, ibt: false, blinding_key: DefaultBlindingKey)
}

/// Compilation options for `abi` and explicit CPU `features` with `DefaultBlindingKey`.
export RxOptions.ForFeatures(abi: Abi, features: cpu.FeatureSet): RxOptions {
    return RxOptions(abi: abi, features: features, code_index: 0, ibt: false, blinding_key: DefaultBlindingKey)
}

/// Compilation options with explicit code-object index, IBT switch, and per-object blinding key.
export RxOptions.WithBlinding(
    abi: Abi,
    features: cpu.FeatureSet,
    code_index: u32,
    ibt: bool,
    blinding_key: u64,
): RxOptions {
    return RxOptions(abi: abi, features: features, code_index: code_index, ibt: ibt, blinding_key: blinding_key)
}

/// Compiled position-independent x86-64 regex code object produced by `Compile`.
export view struct CompiledRegex {
    /// Finished machine code followed by the aligned constant pool and jump tables.
    export bytes: []u8
    /// Length of the executable code section before the constant pool.
    export code_len: int
    /// Relocation records (`Imm32CodeObject` for the frame descriptor).
    export relocs: []masm_x64.Reloc
    /// Target ABI the code was compiled for.
    export abi: Abi
    /// CPU feature set assumed by the compiled code.
    export features: cpu.FeatureSet
    /// Whether `endbr64` IBT landing pads were emitted at entry and jump-table targets.
    export ibt: bool
    /// Number of capture slots (`2 * (capture_count + 1)`).
    export nslots: u32
    /// Number of backtracker registers (`Program.regs`).
    export nregs: u32
    /// Frame size subtracted below the descriptor word (for diagnostics and unwind checks).
    export frame_size: int
    /// Offset of the first instruction after the prologue.
    export body_offset: int
    /// Offset of the shared epilogue (`lea rsp, [rbp]; pop rbp; ret` sequence).
    export epilogue_offset: int
}

/// Slot sorting record used by `ConvertCaptures`.
struct CapSlotAt {
    loc: u64
    slot: u32
}

CapSlotLess(x: &CapSlotAt, y: &CapSlotAt): bool {
    return x.loc < y.loc
}

/// Encodes a `string.Pos` into the regex JIT's `Loc` representation (`(byte << 1) | odd`).
export LocOfPos(pos: string.Pos): u64 {
    var odd: u64 = 0
    if pos.odd {
        odd = 1
    }
    return (pos.byte << 1) | odd
}

/// Stack buffer capacity for allocation-free `ConvertCapturesStack` (covers up to 15 capture groups).
const StackCapOrderLen: int = 32

/// Zero-allocation capture conversion for pure-ASCII subjects (`FlagAscii`, 1 byte == 1 UTF-16 code unit, `start_odd == false`).
export ConvertCapturesAscii(b_len: u64, vals: []u64, out: mut []u32) {
    ns := out.Len()
    if ns == 0 || vals.Len() < ns {
        return
    }
    for i in 0..ns {
        v := vals[i]
        if v == regex.NoLoc {
            out[i] = regex.NoPos
            continue
        }
        vb := v >> 1
        if vb > b_len {
            out[i] = regex.NoPos
            continue
        }
        out[i] = Trunc[u32](vb)
    }
}

/// Shared capture conversion core over caller-provided scratch slice `order` (`order.Len() >= out.Len()`).
ConvertCapturesInto(
    b: []u8,
    start_pos: string.Pos,
    start_unit: u64,
    unicode: bool,
    vals: []u64,
    out: mut []u32,
    order: mut []CapSlotAt,
) {
    ns := out.Len()
    if ns == 0 || vals.Len() < ns {
        return
    }
    start_b := start_pos.byte
    var start_u := start_unit
    var start_odd := start_pos.odd
    if unicode && start_odd && start_u > 0 {
        start_u -= 1
        start_odd = false
    }
    start_end := if start_b <= Cast[u64](b.Len()) { Cast[int](start_b) } else { b.Len() }
    var n := 0
    var low := Cast[u64](start_end)
    for i in 0..ns {
        v := vals[i]
        if v == regex.NoLoc {
            out[i] = regex.NoPos
            continue
        }
        vb := v >> 1
        if vb > Cast[u64](b.Len()) {
            out[i] = regex.NoPos
            continue
        }
        order[n] = CapSlotAt(loc: v, slot: Trunc[u32](i))
        n += 1
        if vb < low {
            low = vb
        }
    }
    (mut order[0..n]).Sort(CapSlotLess)
    var odd: u64 = 0
    if start_odd {
        odd = 1
    }
    var at := Cast[int](low)
    var units := start_u -% odd -% Cast[u64](simd.Utf16LenBytes(b[at..start_end]))
    for k in 0..n {
        i := Cast[int](order[k].slot)
        v := order[k].loc
        to := Cast[int](v >> 1)
        if to >= at && to <= b.Len() {
            units +%= Cast[u64](simd.Utf16LenBytes(b[at..to]))
            at = to
        }
        out[i] = Trunc[u32](units +% (v & 1))
    }
}

/// Allocation-free capture conversion for `out.Len() <= 32`; returns `false` if `out.Len() > 32`.
export ConvertCapturesStack(
    b: []u8,
    start_pos: string.Pos,
    start_unit: u64,
    unicode: bool,
    vals: []u64,
    out: mut []u32,
): bool {
    if out.Len() > StackCapOrderLen {
        return false
    }
    var order: [StackCapOrderLen]CapSlotAt = [CapSlotAt(loc: 0, slot: 0); StackCapOrderLen]
    ConvertCapturesInto(b, start_pos, start_unit, unicode, vals, out, mut order[0..out.Len()])
    return true
}

/// Converts raw `Loc` capture slots from `MatchState.vals[0..nslots]` into UTF-16 indices (`regex.NoPos` for unset),
/// matching `oct_exec.regex`'s `Backtracker.Found` semantics exactly.
export ConvertCaptures(
    a: &Arena,
    b: []u8,
    start_pos: string.Pos,
    start_unit: u64,
    unicode: bool,
    vals: []u64,
    out: mut []u32,
): OutOfMemory!void {
    ns := out.Len()
    if ns == 0 || vals.Len() < ns {
        return
    }
    if ns <= StackCapOrderLen {
        var order: [StackCapOrderLen]CapSlotAt = [CapSlotAt(loc: 0, slot: 0); StackCapOrderLen]
        ConvertCapturesInto(b, start_pos, start_unit, unicode, vals, out, mut order[0..ns])
        return
    }
    var order := try a.Slice[CapSlotAt](ns)
    ConvertCapturesInto(b, start_pos, start_unit, unicode, vals, out, mut order[..])
}

// Explicit byte-offset constants for MatchState (112 bytes) and StackEntry (16 bytes).
// Defined directly as named constants (avoiding same-module CTFE `E0908` and satisfying `oct_lint` `jit-disp`).
const OffStateStackPtr: i32 = 0
const OffStateStackTop: i32 = 8
const OffStateStackCap: i32 = 16
const OffStateValsPtr: i32 = 24
const OffStateValsLen: i32 = 32
const OffStatePollPtr: i32 = 40
const OffStateBudget: i32 = 48
const OffStateStartLoc: i32 = 56
const OffStateResumeLoc: i32 = 64
const OffStateStarN: i32 = 72
const OffStateScanAt: i32 = 80
const OffStateResumePc: i32 = 88
const OffStateResume: i32 = 92
const OffStatePhase: i32 = 96
const OffStateStarLive: i32 = 100
const OffStateSticky: i32 = 104

const OffEntryOp: i32 = 0
const OffEntryIdx: i32 = 4
const OffEntryLoc: i32 = 8
const SizeOfStackEntry: int = 16
const SizeOfU64: int = 8
