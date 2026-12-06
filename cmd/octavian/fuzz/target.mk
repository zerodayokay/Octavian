// Why: Implements the persistent child binary wire protocol for `octavian_fuzz --fuzz-target=<name>`.
// What: `FuzzHello`, `FuzzTargetFlag`, `FuzzTargetArg`, `ServeEnd`, `ServeTarget`, `ResolveFuzzTarget`, and `RunFuzzTarget`.
// How: Sends the `LXFZ` hello and input cap, then reads length-prefixed byte inputs into a preallocated buffer, runs the resolved target, and writes coverage IDs without per-input allocation.

import oct_checking.fuzzio
import oct_checking.targets

//

/// The hello's four bytes.
export const FuzzHello: [4]u8 = [0x4C, 0x58, 0x46, 0x5A]

/// The flag that selects the child mode.
export const FuzzTargetFlag: str = "--fuzz-target="

/// The target `args` names with FuzzTargetFlag, or none when no argument has the flag.
export FuzzTargetArg(args: []str): ?str from args {
    for arg in args {
        if arg.Len() > FuzzTargetFlag.Len() && arg[0..FuzzTargetFlag.Len()] == FuzzTargetFlag {
            return some(arg[FuzzTargetFlag.Len()..])
        }
    }
    return none
}

/// How the child loop ended.
export enum ServeEnd {
    /// The driver closed stdin: status 0.
    Done
    /// A request longer than the target's cap, a cut request, or a failed read or write: status 2.
    BadWire
}

/// Runs `row`'s body over every request `r` holds, answering each on `w`, after the hello. `buf` holds one input and
/// is at least `row.max_len` bytes; nothing is allocated per input.
export ServeTarget(r: mut Reader, w: mut Writer, row: &targets.TargetRow, buf: mut []u8): ServeEnd {
    if !WriteHello(w, row.max_len) {
        return ServeEnd.BadWire
    }
    var head: [4]u8 = [0; 4]
    for {
        got := r.ReadAll(mut head[..]) else {
            return ServeEnd.BadWire
        }
        if got == 0 {
            return ServeEnd.Done
        }
        n := int(GetU32(head[..]))
        if got != 4 || n > row.max_len || n > buf.Len() {
            return ServeEnd.BadWire
        }
        if n > 0 {
            body_got := r.ReadAll(mut buf[0..n]) else {
                return ServeEnd.BadWire
            }
            if body_got != n {
                return ServeEnd.BadWire
            }
        }
        var hits := targets.CovHits.New()
        row.body(mut hits, buf[0..n])
        if !WriteReply(w, hits.Ids()) {
            return ServeEnd.BadWire
        }
    }
}

/// Resolves any registered `octavian_fuzz --fuzz-target=<name>` target across `oct_checking.targets`,
/// `oct_checking.fuzzio`, and `cmd/octavian/fuzz` (`cdp`).
export ResolveFuzzTarget(name: str): ?targets.TargetRow {
    if row := targets.TargetOf(name) {
        return some(row)
    }
    if row := fuzzio.ExtraTargetOf(name) {
        return some(row)
    }
    if name == "cdp" {
        return some(targets.TargetRow(name: "cdp", body: BodyCdp, max_len: CdpFuzzMaxLen))
    }
    return none
}

/// The child mode's entry: serves target `name` on stdin and stdout and gives the exit status (0 at the end of
/// input, 2 for an unknown target or a bad wire).
export RunFuzzTarget(sys: &System, name: str): int {
    row := ResolveFuzzTarget(name) else {
        sys.PrintErr("octavian_fuzz: unknown fuzz target '{n}'\n", (n: name)) else {}
        return 2
    }
    var buf := sys.arena.Slice[u8](row.max_len) else {
        return 2
    }
    var r := sys.Stdin()
    var w := sys.Stdout()
    return match ServeTarget(mut r, mut w, &row, buf) {
        ServeEnd.Done { 0 }
        ServeEnd.BadWire { 2 }
    }
}

WriteHello(w: mut Writer, max_len: int): bool {
    var out: [8]u8 = [0; 8]
    (mut out[0..4]).CopyFrom(FuzzHello[..])
    PutU32(mut out[4..8], Trunc[u32](max_len))
    w.Bytes(out[..]) else {
        return false
    }
    w.Flush() else {
        return false
    }
    return true
}

// One reply: the count, then the ids, flushed so the driver sees it at once.
WriteReply(w: mut Writer, ids: []u32): bool {
    var word: [4]u8 = [0; 4]
    PutU32(mut word[..], Trunc[u32](ids.Len()))
    w.Bytes(word[..]) else {
        return false
    }
    for id in ids {
        PutU32(mut word[..], id)
        w.Bytes(word[..]) else {
            return false
        }
    }
    w.Flush() else {
        return false
    }
    return true
}

PutU32(out: mut []u8, v: u32) {
    out[0] = Trunc[u8](v)
    out[1] = Trunc[u8](v >> 8)
    out[2] = Trunc[u8](v >> 16)
    out[3] = Trunc[u8](v >> 24)
}

GetU32(b: []u8): u32 {
    return u32(b[0]) | (u32(b[1]) << 8) | (u32(b[2]) << 16) | (u32(b[3]) << 24)
}
