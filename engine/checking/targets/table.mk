// Why: the fuzz driver needs a unified lookup table mapping --fuzz-target=<name> to bounded target bodies and hit sets.
// What: MaxHits, CovHits, TargetBody, MkFuzzMaxLen, TargetRow, TargetOf, DeserializeMaxLen, MagicMaxLen, MagicCovBase, and FuzzMagic.
// How: stores deduplicated coverage ids per run and dispatches named targets over fixed-size input caps.

import oct_base.num
import oct_exec.serialize
import oct_front.lumen.verify
import oct_front.prism

/// The most coverage ids one input reports. An input reaching more keeps the first ones; the driver still sees new
/// ids on later inputs, since each input reports its own.
export const MaxHits: int = 64

/// The coverage ids one input reached, each once.
/// table replaces this list as the source of ids, and the wire reply (oct_shell.fuzz) keeps its shape.
export struct CovHits {
    /// How many ids are set.
    export n: int
    // The ids, in the order first reached; the first `n` are set.
    buf: [MaxHits]u32
}

/// An empty set of hits.
export CovHits.New(): CovHits {
    return CovHits(n: 0, buf: [0; MaxHits])
}

/// Records id `id`; a repeat or an id past MaxHits is dropped. O(MaxHits) at worst, on a fuzz path only.
export CovHits.Hit(mut self, id: u32) {
    for i in 0..self.n {
        if self.buf[i] == id {
            return
        }
    }
    if self.n < MaxHits {
        self.buf[self.n] = id
        self.n += 1
    }
}

/// The ids reached, in order.
export CovHits.Ids(&self): []u32 from self {
    return self.buf[0..self.n]
}

/// A target body: one input, and the hits it records. A broken property panics.
export type TargetBody = fn(mut CovHits, []u8)

/// The largest input each target is sized for: fixed heaps and stacks handle 4,096-byte
/// fuzz inputs (doc, std, testing.md:55@634b9d2d), so the driver cuts their inputs there, and only `magic` takes the
/// driver's inputs over 4,096 bytes (AES).
export const MkFuzzMaxLen: int = 4096

/// One row of the table: the target's name as `tools/fuzz/targets.txt` gives it, its body and its input cap.
export struct TargetRow {
    /// The target name.
    export name: str
    /// The body.
    export body: TargetBody
    /// The largest input the body is sized for.
    export max_len: int
}

/// The body and input cap of target `name`; none for a name the table does not hold. `bytecode` is the verifier
/// half alone: its cache half (lumen, cache's FuzzBytecode) lives in a test file, which no other member can call,
/// script evaluation target.
export TargetOf(name: str): ?TargetRow {
    return match name {
        "parse" { some(TargetRow(name: name, body: BodyParse, max_len: MkFuzzMaxLen)) }
        "numconv" { some(TargetRow(name: name, body: BodyNumconv, max_len: MkFuzzMaxLen)) }
        "bytecode" { some(TargetRow(name: name, body: BodyBytecodeVerify, max_len: MkFuzzMaxLen)) }
        "deserialize" { some(TargetRow(name: name, body: BodyDeserialize, max_len: DeserializeMaxLen)) }
        "spectrum" { some(TargetRow(name: name, body: FuzzSpectrumHits, max_len: MkFuzzMaxLen)) }
        "magic" { some(TargetRow(name: name, body: FuzzMagic, max_len: MagicMaxLen)) }
        _ { none }
    }
}

// Target bodies that do not record coverage hits yet.

BodyParse(hits: mut CovHits, data: []u8) {
    _ = hits
    prism.FuzzParse(data)
}

BodyNumconv(hits: mut CovHits, data: []u8) {
    _ = hits
    num.FuzzNumconv(data)
}

BodyBytecodeVerify(hits: mut CovHits, data: []u8) {
    _ = hits
    verify.FuzzBytecodeVerify(data)
}

/// Long-input cap for `deserialize`.
export const DeserializeMaxLen: int = 16384

BodyDeserialize(hits: mut CovHits, data: []u8) {
    _ = hits
    serialize.FuzzDeserialize(data)
}

/// The input cap of `magic`: past 4,096 bytes, so the driver's long inputs are exercised end to end.
export const MagicMaxLen: int = 16384

/// The coverage ids of `magic`'s three compares ('s planted magic).
export const MagicCovBase: u32 = 0xF000

/// The test target `magic`: three nested byte compares, each with its own coverage id, guard a panic, so
/// only an input starting with "OCTAVIAN" reaches it. The unguided driver needs about 2^24 tries for it; the guided one
/// keeps each input that passes one more compare.
export FuzzMagic(hits: mut CovHits, data: []u8) {
    if data.Len() < 3 || data[0] != 0x4C {
        return
    }
    hits.Hit(MagicCovBase)
    if data[1] != 0x55 {
        return
    }
    hits.Hit(MagicCovBase + 1)
    if data[2] != 0x58 {
        return
    }
    hits.Hit(MagicCovBase + 2)
    // The planted finding of the checking-only test target magic: the driver's acceptance needs it reached.
    // INVARIANT magic-planted: no engine path calls FuzzMagic; only the fuzz driver's magic target reaches this.
    Panic("magic: the planted 3-byte magic was found")
}
