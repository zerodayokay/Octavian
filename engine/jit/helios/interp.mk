// Why: Defines the test-only Helios IR interpreter outcome types, exit frame snapshots, and link-isolation sentinel.
// What: `InterpSentinel`, `OutcomeKind`, `ExitFrame`, and `Outcome` (`Same`).
// How: Provides structural outcome comparison (`Outcome.Same`) for differential pass testing while keeping interpreter code reachable only from tests and fuzz targets via `InterpSentinel` verification.

import helios_ir

/// Link-isolation marker verified absent from release `octavian` binaries.
export const InterpSentinel: str = "HELIOS_IR_INTERP_SENTINEL"

/// How a run ended.
export enum OutcomeKind {
    /// `Return` of `Outcome.value`.
    Returned
    /// `ReturnSentinel` of `Outcome.value` (`SentinelExc` or `SentinelTerm`).
    Sentinel
    /// A failing check or an `Exit`: `Outcome.check`, `Outcome.frames`, `Outcome.node`.
    Exited
    /// The model's fuel ran out (a loop that does not end).
    OutOfFuel
    /// The graph is not well formed where the run went (`Outcome.node`, `Outcome.why`).
    Malformed
    /// The run reached an op the model does not evaluate (the vector ops, a Float16 element; `Outcome.node`). A pass
    /// test rejects this kind and `Malformed` in either run: `Same` calls two of them alike, which proves nothing.
    Unsupported
}

/// One frame of an exit, innermost first: its resume point and the value words the exit writes for its frame state
/// (`FsRegs` header values, then one per register after `this`, each boxed by its node's representation as exit
/// recipes box, `word.OptimizedOut` for a dead one).
export view struct ExitFrame {
    /// The code record's index in the compile's table.
    export code: u32
    /// The bytecode offset the baseline resumes at.
    export offset: u32
    /// The pending call result's register (sem numbering: value `FsThis + pending`), or `helios_ir.NoReg`.
    export pending: u32
    /// The frame state's values.
    export values: []u64
}

/// The result of a run.
export view struct Outcome {
    /// How it ended.
    export kind: OutcomeKind
    /// The returned value, or the sentinel immediate.
    export value: u64
    /// An exit's kind.
    export check: helios_ir.CheckKind
    /// The exiting, malformed or unsupported node, or `helios_ir.NoNode`.
    export node: helios_ir.NodeId
    /// An exit's frames, innermost first.
    export frames: []ExitFrame
    /// Why a run is `InterpMalformed`, with `InterpSentinel`.
    export why: str
}

/// True when two runs ended alike: the same kind, and the same value, or the same exit kind and frames (code,
/// offset, pending register and every value). Node ids are not compared: a pass renumbers nothing it keeps, but
/// two graphs need not share ids.
export Outcome.Same(&self, other: &Outcome): bool {
    if self.kind != other.kind {
        return false
    }
    return match self.kind {
        .Returned | .Sentinel { self.value == other.value }
        .Exited { self.check == other.check && InterpSameFrames(self.frames, other.frames) }
        _ { true }
    }
}

// True when two frame lists agree field by field.
InterpSameFrames(x: []ExitFrame, y: []ExitFrame): bool {
    if x.Len() != y.Len() {
        return false
    }
    for i in 0..x.Len() {
        fx := &x[i]
        fy := &y[i]
        if fx.code != fy.code || fx.offset != fy.offset || fx.pending != fy.pending || fx.values.Len() != fy.values.Len() {
            return false
        }
        for k in 0..fx.values.Len() {
            if fx.values[k] != fy.values[k] {
                return false
            }
        }
    }
    return true
}
