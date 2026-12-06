// Why: Defines the `oct_exec.regex` bytecode ISA, `Program` representation, `Analysis` metadata, and package `Layer` witness.
// What: `Layer`, `Engine`, `OpFail`..`OpMark`, `AssertBegin`..`AssertNotWordFold`, `FailPc`, `Inst`, `Range`, `Set`, `Analysis`, `Program`, and `Program.InSet`.
// How: Uses explicit relative-independent jump targets and an ASCII bitmap plus non-ASCII sorted ranges in `Set` so compiled programs work uniformly in both the Pike VM and backtracker.

// oct_exec.regex: RegExp analysis and the engines.

// A pattern Prism parsed (`oct_front.prism/regexp`, 13 9.1) compiles here to a Program. Analysis picks the engine:
// the automaton, a Pike VM with thread priorities (`pike.mk`), takes every pattern with no backreference and no
// lookaround within its bounds; every other pattern goes to the backtracker (`backtrack.mk`). The program records
// what the search needs before any thread runs: a leading `^`, a literal prefix and a byte every match contains,
// searched with `std.simd` (`search.mk`). Both engines run under one caller loop (`exec.mk`).

// Positions are UTF-16 indices, as `lastIndex` and the match's indices are, over the subject's WTF-8 bytes in place:
// without `u` or `v` a step is one code unit (a pair's halves are two steps), with them one code point (`input.mk`).
// A match is resumable: it returns `Status.Poll` every 4,096 steps so its caller polls the interrupt word (13 9.5,
// BI3) and calls it again with the subject's bytes, which a collection may have moved.

import oct_front.prism.regexp
import oct_object.string

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + regexp.Layer() + string.Layer()
}

/// The engine analysis picks for a pattern (13 9.2).
export enum Engine {
    /// The Pike VM: linear in the input times the pattern (BI11).
    Automaton
    /// The backtracker over an explicit stack: every pattern.
    Backtrack
}

/// Opcodes of `Inst.op`. Every target is explicit, so a run of instructions can be copied with its targets moved
/// (`compile.mk`'s fresh iterations).
/// Fails the thread (pc 0 of every program).
export const OpFail: u8 = 0
/// Unit `x`, then `y`.
export const OpChar: u8 = 1
/// A unit in set `x` (`Program.sets`), then `y`.
export const OpSet: u8 = 2
/// `x` first, then `y` (the thread priority of 13 9.2).
export const OpSplit: u8 = 3
/// Goes to `x`.
export const OpJmp: u8 = 4
/// Records the position in capture slot `x`, then `y`.
export const OpSave: u8 = 5
/// Clears capture slots `x .. z` (RepeatMatcher's step 4), then `y`.
export const OpReset: u8 = 6
/// Assertion `x` (the `Assert` constants) holds here, then `y`.
export const OpAssert: u8 = 7
/// The pattern matched.
export const OpMatch: u8 = 8

/// The backtracker's own opcodes (13 9.2; `btcompile.mk`, `backtrack.mk`); the automaton's program never holds them.
/// The unit before the position is `x`; the position moves back over it (lookbehind), then `y`.
export const OpCharBack: u8 = 9
/// The unit before the position is in set `x`; the position moves back over it, then `y`.
export const OpSetBack: u8 = 10
/// The `z` bytes `Program.bytes[x ..]` (whole code points) are next, then `y`.
export const OpString: u8 = 11
/// A backreference to the groups `Program.pool[x .. x + (z >> 2)]` (the one that took part), `z` bit 0 backward and
/// bit 1 case-insensitive, then `y`.
export const OpBackref: u8 = 12
/// Register `x` becomes 0, then `y` (a counted loop's start).
export const OpCntInit: u8 = 13
/// A counted loop's head: its `LoopInfo` at `Program.pool[x ..]`, its body's entry `y`.
export const OpLoop: u8 = 14
/// A counted loop's body end: the empty check and the count (`Program.pool[x ..]`), then the head `y`.
export const OpLoopEnd: u8 = 15
/// Greedy repetition of one unit (`Program.pool[x ..]`: kind, unit or set, min, max), then `y`.
export const OpStar: u8 = 16
/// A lookaround's start (`Program.pool[x ..]`: register, continuation, negative), its body `y`.
export const OpLook: u8 = 17
/// A lookaround's body end (`Program.pool[x ..]`).
export const OpLookEnd: u8 = 18
/// Register `x` takes the position (a nullable loop's iteration start), then `y`.
export const OpMark: u8 = 19

/// Assertions of `OpAssert`.
/// `^` without `m`: the start of the input.
export const AssertBegin: u32 = 0
/// `^` with `m`: the start of the input or after a line terminator.
export const AssertBeginLine: u32 = 1
/// `$` without `m`: the end of the input.
export const AssertEnd: u32 = 2
/// `$` with `m`: the end of the input or before a line terminator.
export const AssertEndLine: u32 = 3
/// `\b`.
export const AssertWord: u32 = 4
/// `\B`.
export const AssertNotWord: u32 = 5
/// `\b` with `u` or `v` and `i`, whose word characters add those that canonicalize to one (22.2.2.9.4).
export const AssertWordFold: u32 = 6
/// `\B` with `u` or `v` and `i`.
export const AssertNotWordFold: u32 = 7

/// The pc every program fails to.
export const FailPc: u32 = 0

/// One instruction of the automaton's program (16 bytes).
export struct Inst {
    export op: u8
    export x: u32
    export y: u32
    export z: u32
}

/// An inclusive range of units (code points with `u` or `v`).
export struct Range {
    export lo: u32
    export hi: u32
}

/// A character set: the ASCII members as a 128-bit map, the rest as sorted disjoint ranges
/// `Program.ranges[start .. start + len]`, all at or above 0x80.
export struct Set {
    export ascii_lo: u64
    export ascii_hi: u64
    export start: u32
    export len: u32
}

/// What analysis records for the search (13 9.2).
export view struct Analysis {
    /// Every match starts at unit 0: a leading `^` without `m`.
    export anchored_start: bool
    /// WTF-8 bytes every match starts with (whole code points only); empty when there are none.
    export prefix: []u8
    /// A byte every match contains, or none.
    export required: ?u8
}

/// A compiled pattern, for the engine `engine` names: the automaton's program, or the backtracker's, which adds its
/// own opcodes, literal bytes, data pool and registers.
export view struct Program {
    export engine: Engine
    export flags: regexp.RegexFlags
    /// Capture slots: two per group, group 0 the match.
    export slots: u32
    export insts: []Inst
    export sets: []Set
    export ranges: []Range
    /// The backtracker's literal runs (`OpString`).
    export bytes: []u8
    /// The backtracker's instruction data: backreference groups, loop, star and lookaround records.
    export pool: []u32
    /// The backtracker's registers (loop counts, marks, lookaround stack heights).
    export regs: u32
    /// The pc a match starts at.
    export start: u32
    export analysis: Analysis
}

/// True when set `s` of program `p` holds unit `c`.
export Program.InSet(&self, s: u32, c: u32): bool {
    st := self.sets[Cast[int](s)]
    if c < 64 {
        return (st.ascii_lo >> u64(c)) & 1 != 0
    }
    if c < 128 {
        return (st.ascii_hi >> u64(c - 64)) & 1 != 0
    }
    // Binary search for the last range starting at or below c.
    var lo := Cast[int](st.start)
    var hi := lo + Cast[int](st.len)
    for lo < hi {
        mid := lo + (hi - lo) / 2
        r := self.ranges[mid]
        if c < r.lo {
            hi = mid
        } else if c > r.hi {
            lo = mid + 1
        } else {
            return true
        }
    }
    return false
}

/// True when an `OpStar` over `OpSet(set_idx)` can safely omit pushing `FrameGive`:
/// `next_pc` leads through `OpSave`/`OpJmp` directly to `OpMatch`, or directly to a disjoint ASCII `OpChar`/`OpString`.
/// Shared by both `Backtracker` and `jit/rx` so step counts and backtracking behavior remain identical.
export Program.IsPossessiveStarSet(&self, set_idx: u32, next_pc: u32): bool {
    var cur := next_pc
    for _ in 0..8 {
        if Cast[int](cur) >= self.insts.Len() {
            return false
        }
        ins := self.insts[Cast[int](cur)]
        if ins.op == OpSave {
            cur = ins.y
            continue
        }
        if ins.op == OpJmp {
            cur = ins.x
            continue
        }
        if ins.op == OpMatch {
            return true
        }
        if ins.op == OpChar {
            return ins.x < 128 && !self.InSet(set_idx, ins.x)
        }
        if ins.op == OpString && ins.z > 0 && Cast[int](ins.x) < self.bytes.Len() {
            b0 := u32(self.bytes[Cast[int](ins.x)])
            return b0 < 128 && !self.InSet(set_idx, b0)
        }
        return false
    }
    return false
}
