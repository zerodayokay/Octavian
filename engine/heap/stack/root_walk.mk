// Why: all root scanners and heap verifiers must share one single authoritative stack-walking implementation across Lumen, Glint, and Helios frames.
// What: `RootVisitor`, `WalkCounts`, `WalkError`, and `WalkRoots`.
// How: walks the VM-stack frame chain downward from `cx.lumen_fp` and pairs each native marker with the `cx.entry_top` entry-record chain, rejecting loops, unaligned records, or out-of-bounds spans.

import cx
import trusted

// The VM stack is a chain of records linked through cell 0, each holding the base of the record below it:
// Lumen frames (`PushFrame` writes `cx.lumen_fp` there) and native marker frames. The innermost record is at
// `cx.lumen_fp` when `cx.vm_sp` is nonzero; the bottom record is at base 0, and every other record's cell 0 is
// strictly below its own base, so the walk ends on every input. Each record must also end at or below the
// base of the record above it (`cx.vm_sp` for the innermost), bounding every scan range to committed memory.
// Each marker stands for one activation of generated code, whose entry record (CT1.4) its cell 2 names. Walking
// inward to outward, the markers meet the entry records in the order of the chain from `cx.entry_top`, so the walk
// pairs each marker with the next record of that chain (CT1.2) and follows the chain through each record's
// `prev_entry_top` (CT1.4). The chain advances once per marker, so its walk is bounded by the cell-0 chain's.

/// A root scanner's view of the VM stack's value cells (CT3.4): called once per Lumen frame with the frame's traced
/// cells, CT1.1's range, as VM-stack byte offsets `[lo, hi)`, 8-byte aligned. A moving collector rewrites the cells
/// it moves in place, through `vs` (CT3.5).
export interface RootVisitor {
    /// Visits the value cells at byte offsets `[lo, hi)` of `vs`.
    VmCells(mut self, vs: mut VmStack, lo: u64, hi: u64)
}

/// What a walk found: Lumen frames, activations of generated code (marker and entry record pairs), and traced cells.
export struct WalkCounts {
    /// Lumen frames visited.
    export frames: u64
    /// Native marker frames, each paired with its entry record.
    export activations: u64
    /// Value cells handed to the visitor.
    export cells: u64
}

/// A record's cell 0 is not below its base, or the record extends past the record above it (`fp` its base).
export error BrokenFrameChain(fp: u64)

/// The marker at `fp` names `entry_record`, but the next entry record of the chain is `expected`.
export error UnpairedMarker(fp: u64, entry_record: u64, expected: u64)

/// An entry record is outside the supplied stack bounds or its native activation fails validation.
export error BrokenEntryChain(entry_record: u64)

/// The entry record at `entry_record` has no marker on the VM stack.
export error UnpairedEntry(entry_record: u64)

/// Why a walk stopped: the stacks are inconsistent. The verifier reports it; a collection cannot go on.
export type WalkError = BrokenFrameChain | UnpairedMarker | BrokenEntryChain | UnpairedEntry

/// Walks the agent's stacks once: hands every Lumen frame's traced cells to `v` by the frame scan rule, the
/// args-only rule included, skips header cells 0 to 4 and the marker frames, and pairs each marker with its entry
/// record while following the entry-record chain, whose records it reads only on the running task's live
/// stack, so it runs on the task that holds them. Reads A and R from `code_table`. Fails, with
/// nothing more visited, when the stacks are inconsistent; never panics. O(frames + cells), no allocation.
export WalkRoots[V: RootVisitor](c: &cx.Cx, vs: mut VmStack, code_table: &trusted.CodeTable, v: mut V): WalkError!WalkCounts {
    return try WalkRootsMode(c, vs, code_table, v, none, none, WalkLumen)
}

const WalkLumen: int = 0
const WalkFirstGlint: int = 1
const WalkHeliosPreflight: int = 2
const WalkHeliosVisit: int = 3

WalkRootsMode[V: RootVisitor](c: &cx.Cx, vs: mut VmStack, code_table: &trusted.CodeTable, v: mut V,
    native: ?&FirstGlintFrames, helios: ?&OwnedHeliosFrame, const mode: int): WalkError!WalkCounts {
    var counts := WalkCounts(frames: 0, activations: 0, cells: 0)
    var entry := u64(c.entry_top)
    var exit := ExitRecord(fp: 0, pc: 0)
    var live := LiveTaskStack(sp: 0, top: 0)
    var floor: u64 = 0
    var lumen_top: u64 = 0
    var helios_lumen := false
    if mode != WalkLumen {
        if u64(c.vm_base) != vs.Base() || c.vm_sp > vs.CommittedBytes() {
            fail BrokenFrameChain(fp: c.lumen_fp)
        }
        if mode == WalkFirstGlint {
            live = RunningStack() else { fail BrokenEntryChain(entry_record: entry) }
        }
        exit = ExitOf(c)
    }
    if c.vm_sp != 0 {
        var fp := c.lumen_fp
        var upper := c.vm_sp
        for {
            if fp >= upper {
                fail BrokenFrameChain(fp: fp)
            }
            room := (upper - fp) >> 3
            if mode != WalkLumen {
                if ((fp | upper) & 7) != 0 || room < NativeMarkerCells {
                    fail BrokenFrameChain(fp: fp)
                }
                code_cell := vs.ReadFrameCell(fp, CellCodeRecord)
                if IsNativeMarkerCell(code_cell) {
                    if code_cell != EncodeNativeMarkerCell() || room != NativeMarkerCells || lumen_top == 0 {
                        fail BrokenFrameChain(fp: fp)
                    }
                } else if room < LumenHeaderFixedCells {
                    fail BrokenFrameChain(fp: fp)
                }
            }
            sr := ComputeScanRange(&*vs, fp, code_table)
            if sr.is_native_marker {
                if room < NativeMarkerCells {
                    fail BrokenFrameChain(fp: fp)
                }
                try PairMarker(&*vs, fp, entry)
                rec := (if mode == WalkLumen {
                    ReadEntryRecord(entry)
                } else if mode == WalkFirstGlint {
                    live.ReadFirstGlintEntry(entry)
                } else {
                    if frame := helios {
                        if frame.entry == entry { some(frame.record) } else { none }
                    } else {
                        none
                    }
                }) else { fail BrokenEntryChain(entry_record: entry) }
                if mode != WalkLumen {
                    // EnterRoute saves the top of the full Lumen reservation directly above the marker.
                    if rec.caller_vm_sp != lumen_top {
                        fail BrokenEntryChain(entry_record: entry)
                    }
                    if mode == WalkFirstGlint {
                        frames := native else { fail BrokenEntryChain(entry_record: entry) }
                        if !frames.WalkActivation(&live, code_table, entry, &rec, exit, floor) {
                            fail BrokenEntryChain(entry_record: entry)
                        }
                        floor = entry + FirstGlintEntrySpan
                    } else if mode == WalkHeliosPreflight && !helios_lumen {
                        fail BrokenEntryChain(entry_record: entry)
                    }
                    exit = rec.SavedExit()
                    lumen_top = 0
                }
                entry = rec.prev_entry_top
                counts.activations += 1
            } else {
                if sr.end_cell > room {
                    fail BrokenFrameChain(fp: fp)
                }
                if mode == WalkHeliosPreflight {
                    frame := helios else { fail BrokenEntryChain(entry_record: entry) }
                    helios_lumen = sr.args_only && frame.lumen_fp == fp && frame.MatchesLumen(&*vs, code_table, upper - fp)
                } else {
                    lo := fp + (sr.first_cell << 3)
                    hi := fp + (sr.end_cell << 3)
                    v.VmCells(vs, lo, hi)
                }
                counts.frames += 1
                counts.cells += sr.TracedCount()
                if mode != WalkLumen {
                    lumen_top = upper
                }
            }
            if fp == 0 {
                if mode != WalkLumen && vs.ReadFrameCell(0, CellCallerVmSp) != 0 {
                    fail BrokenFrameChain(fp: fp)
                }
                break
            }
            prev := vs.ReadFrameCell(fp, CellCallerVmSp)
            if prev >= fp {
                fail BrokenFrameChain(fp: fp)
            }
            upper = fp
            fp = prev
        }
    }
    if entry != 0 {
        fail UnpairedEntry(entry_record: entry)
    }
    if mode != WalkLumen && (exit.fp != 0 || exit.pc != 0) {
        fail BrokenEntryChain(entry_record: 0)
    }
    return counts
}

// Pairs the marker at `fp` with `entry`, the next record of the chain (CT1.2).
PairMarker(vs: &VmStack, fp: u64, entry: u64): WalkError!void {
    m := vs.ReadNativeMarker(fp)
    if entry == 0 || m.entry_record != entry {
        fail UnpairedMarker(fp: fp, entry_record: m.entry_record, expected: entry)
    }
}
