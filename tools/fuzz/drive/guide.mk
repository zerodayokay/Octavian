// Why: Implements the I/O-free coverage-guided fuzzing state machine, dictionary parser, and crash signature extractor.
// What: `DriverMaxLen`, `ExecKind`, `Finding`, `GuideConfig`, `Guide`, `Guide.New`, `Guide.CapInputs`, `Guide.Kept`, `Guide.KeptInput`, `Guide.Next`, `Guide.Record`, `InsertToken`, `ParseDict`, `CrashSignature`, and `HashHex`.
// How: Queues initial seeds before mutating/splicing kept inputs, retains inputs that uncover new coverage IDs, and deduplicates findings by `(kind, signature)`.

/// The driver's own input cap: the child's hello lowers it to its target's (Guide.CapInputs); past Mk's 4,096 bytes,
/// so targets sized for more get longer inputs.
export const DriverMaxLen: int = 1 << 20

/// How one run of an input ended.
export enum ExecKind {
    /// The body returned: its coverage ids are recorded.
    Ok
    /// The body broke a property and the process terminated (a Mk panic exits 101).
    Crash
    /// No reply within the per-input time limit.
    Hang
}

/// One deduplicated finding: its signature, how it ended, how many runs gave it, and the first input that did.
export view struct Finding {
    /// The panic message and site, or the hang signature.
    export signature: str
    /// Crash or hang.
    export kind: ExecKind
    /// The runs that gave this signature.
    export hits: int
    /// The first input that gave it.
    export input: List[u8]
}

/// The settings of one guided run.
export struct GuideConfig {
    /// The PRNG seed: a run is reproducible from its seed and corpus.
    export seed: u64
    /// The largest input handed out (the target's cap from the child's hello; may exceed 4,096 bytes).
    export max_len: int
    /// False for the unguided baseline: no input is kept, so every mutant is of a seed.
    export guided: bool
}

/// The guided loop's state. Everything it keeps lives in its arena; each input it hands out lives in the caller's
/// scratch arena, freed after the run.
export view struct Guide {
    a: &Arena
    cfg: GuideConfig
    rng: u64
    // The inputs kept: the seeds, then each input that set a new coverage id.
    queue: List[List[u8]]
    // How many seeds have been handed out; the seeds run first, unmutated.
    seeds_run: int
    seeds: int
    // The coverage ids seen so far, one bit each.
    seen: List[u64]
    export coverage: int
    export execs: int
    dict: []List[u8]
    export findings: List[Finding]
}

/// A guided loop over `seeds` (copied into `a`) with dictionary `dict`. An
/// empty corpus starts from one zero-filled 4-byte input.
export Guide.New(a: &Arena, cfg: GuideConfig, seeds: []CorpusSeed, dict: []List[u8]): OutOfMemory!Guide from a, dict {
    var q := List[List[u8]].New(a)
    for i in 0..seeds.Len() {
        try q.Push(try CopyCapped(a, seeds[i].data.Items(), cfg.max_len))
    }
    if q.Len() == 0 {
        try q.Push(try CopyCapped(a, b"\x00\x00\x00\x00" [..], cfg.max_len))
    }
    n := q.Len()
    return Guide(
        a: a,
        cfg: cfg,
        rng: cfg.seed,
        queue: q,
        seeds_run: 0,
        seeds: n,
        seen: List[u64].New(a),
        coverage: 0,
        execs: 0,
        dict: dict,
        findings: List[Finding].New(a),
    )
}

/// Lowers the input cap to `cap`, the cap the child's hello names for its target (oct_checking.targets' table).
export Guide.CapInputs(mut self, cap: int) {
    if cap < self.cfg.max_len {
        self.cfg.max_len = cap
    }
}

/// How many inputs the loop keeps (seeds included).
export Guide.Kept(&self): int {
    return self.queue.Len()
}

/// The input kept `i`-th (seeds first).
export Guide.KeptInput(&self, i: int): []u8 from self {
    return self.queue[i].Items()
}

/// The next input to run, in `s`: each seed once, then a mutant of a kept input.
export Guide.Next(mut self, s: &Arena): OutOfMemory!List[u8] from s {
    if self.seeds_run < self.seeds {
        i := self.seeds_run
        self.seeds_run += 1
        return try CopyCapped(s, self.queue[i].Items(), self.cfg.max_len)
    }
    pool := if self.cfg.guided { self.queue.Len() } else { self.seeds }
    parent := self.queue[Pick(mut self.rng, pool)].Items()
    op := NextRng(mut self.rng) % 8
    if op == 0 && pool > 1 {
        other := self.queue[Pick(mut self.rng, pool)].Items()
        return try SpliceBytes(s, parent, other, NextRng(mut self.rng), self.cfg.max_len)
    }
    if op == 1 && self.dict.Len() > 0 {
        return try InsertToken(s, parent, self.dict[Pick(mut self.rng, self.dict.Len())].Items(), NextRng(mut self.rng), self.cfg.max_len)
    }
    return try MutateBytes(s, parent, NextRng(mut self.rng), self.cfg.max_len)
}

/// Records how `input`'s run ended: its coverage ids when it returned (kept when one is new and the run is guided),
/// or a finding with `signature` when it crashed or hung.
export Guide.Record(mut self, input: []u8, kind: ExecKind, signature: str, ids: []u32): OutOfMemory!void {
    self.execs += 1
    if kind != ExecKind.Ok {
        try self.AddFinding(input, kind, signature)
        return
    }
    var fresh := false
    for id in ids {
        if try self.Mark(id) {
            fresh = true
        }
    }
    if fresh && self.cfg.guided {
        try self.queue.Push(try CopyCapped(self.a, input, self.cfg.max_len))
    }
}

// Sets id's bit; true when it was clear.
Guide.Mark(mut self, id: u32): OutOfMemory!bool {
    w := int(id >> 6)
    for self.seen.Len() <= w {
        try self.seen.Push(0)
    }
    bit := u64(1) << u64(id & 63)
    if self.seen[w] & bit != 0 {
        return false
    }
    self.seen.ItemsMut()[w] = self.seen[w] | bit
    self.coverage += 1
    return true
}

// Adds a finding, or increments its hit count when its signature is already known.
Guide.AddFinding(mut self, input: []u8, kind: ExecKind, signature: str): OutOfMemory!void {
    for i in 0..self.findings.Len() {
        if self.findings[i].signature == signature && self.findings[i].kind == kind {
            self.findings.ItemsMut()[i].hits += 1
            return
        }
    }
    try self.findings.Push(Finding(
        signature: try self.a.Fmt("{s}", (s: signature)),
        kind: kind,
        hits: 1,
        input: try CopyCapped(self.a, input, input.Len()),
    ))
}

// A copy of at most `max_len` bytes of `b` in `a`.
CopyCapped(a: &Arena, b: []u8, max_len: int): OutOfMemory!List[u8] from a {
    n := if b.Len() < max_len { b.Len() } else { max_len }
    var out := List[u8].New(a)
    for i in 0..n {
        try out.Push(b[i])
    }
    return out
}

// A uniform index below `n` (n > 0).
Pick(rng: mut u64, n: int): int {
    return Cast[int](NextRng(rng) % Trunc[u64](n))
}

/// `parent` with dictionary token `tok` written over it, or inserted, at a random offset, cut to `max_len`.
export InsertToken(a: &Arena, parent: []u8, tok: []u8, seed: u64, max_len: int): OutOfMemory!List[u8] from a {
    var rng := seed
    at := Pick(mut rng, parent.Len() + 1)
    insert := NextRng(mut rng) & 1 == 0
    var out := List[u8].New(a)
    for i in 0..at {
        try out.Push(parent[i])
    }
    for b in tok {
        try out.Push(b)
    }
    rest := if insert { at } else { at + tok.Len() }
    var j := rest
    for j < parent.Len() {
        try out.Push(parent[j])
        j += 1
    }
    for out.Len() > max_len {
        _ = out.Pop()
    }
    return out
}

/// Parses a dictionary file: one token per line, `#` lines and blank lines skipped, `\xHH` an escaped byte and `\\`
/// a backslash.
export ParseDict(a: &Arena, text: str): FuzzError!List[List[u8]] from a {
    var out := List[List[u8]].New(a)
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimAscii(raw)
        if line.Len() == 0 || line.AsBytes()[0] == 35 {
            continue
        }
        try out.Push(try Unescape(a, line.AsBytes()))
    }
    return out
}

// One dictionary line's bytes, with `\xHH` and `\\` decoded.
Unescape(a: &Arena, b: []u8): FuzzError!List[u8] from a {
    var out := List[u8].New(a)
    var i := 0
    for i < b.Len() {
        if b[i] != 92 {
            try out.Push(b[i])
            i += 1
        } else if i + 1 < b.Len() && b[i + 1] == 92 {
            try out.Push(92)
            i += 2
        } else if i + 3 < b.Len() && b[i + 1] == 120 {
            hi := HexVal(b[i + 2]) else { fail BadRegistry }
            lo := HexVal(b[i + 3]) else { fail BadRegistry }
            try out.Push(Trunc[u8](hi * 16 + lo))
            i += 4
        } else {
            fail BadRegistry
        }
    }
    return out
}

HexVal(c: u8): ?int {
    if c >= 48 && c <= 57 {
        return some(int(c - 48))
    }
    if c >= 97 && c <= 102 {
        return some(int(c - 87))
    }
    if c >= 65 && c <= 70 {
        return some(int(c - 55))
    }
    return none
}

/// The signature of a crash from the child's stderr: the first `panic:` line, which holds Mk's message and
/// its failure site; otherwise the formatted exit status.
export CrashSignature(a: &Arena, stderr: str, code: int): OutOfMemory!str from a {
    lines := try SplitLines(a, stderr)
    items := lines.Items()
    for i in 0..items.Len() {
        line := TrimAscii(items[i])
        if FindSub(line, "panic", 0) == 0 {
            return try a.Fmt("{l}", (l: line))
        }
    }
    return try a.Fmt("exit {c}", (c: code))
}

/// The FNV-1a 64-bit hash of `b` in hex: a kept input's file name in the shared corpus directory.
export HashHex(a: &Arena, b: []u8): OutOfMemory!str from a {
    var h: u64 = 0xCBF2_9CE4_8422_2325
    for x in b {
        h = (h ^ u64(x)) *% 0x0000_0100_0000_01B3
    }
    return try a.Fmt("{h:016x}", (h: h))
}
