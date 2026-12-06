// Why: Tests coverage-guided fuzzing, finding deduplication, input length caps, dictionary parsing, and crash signatures.
// What: `MagicRun`, `RunMagic`, `MagicBudget`, and four `test` blocks exercising `Guide`, `ParseDict`, `InsertToken`, and `CrashSignature`.
// How: Uses an in-process 3-byte magic branch target to confirm guided exploration finds the crash within budget while unguided runs do not.

// Three nested byte comparisons with per-branch coverage IDs guarding a crash.
MagicRun(input: []u8, ids: mut List[u32]): OutOfMemory!ExecKind {
    if input.Len() < 3 || input[0] != 0x4C {
        return ExecKind.Ok
    }
    try ids.Push(1)
    if input[1] != 0x55 {
        return ExecKind.Ok
    }
    try ids.Push(2)
    if input[2] != 0x58 {
        return ExecKind.Ok
    }
    return ExecKind.Crash
}

// Runs `g` for at most `budget` executions, or until its first finding; gives the executions run.
RunMagic(a: &Arena, g: mut Guide, budget: int): OutOfMemory!int {
    for g.execs < budget && g.findings.Len() == 0 {
        var s := try a.Sub()
        defer s.Free()
        input := try g.Next(&s)
        var ids := List[u32].New(&s)
        kind := try MagicRun(input.Items(), mut ids)
        try g.Record(input.Items(), kind, "panic: magic", ids.Items())
    }
    return g.execs
}

// The execution budget of the acceptance check: a fixed count, not wall-clock time, so the run is reproducible
// (seed 1; the guided run's figure is printed).
const MagicBudget: int = 200_000

test "guided finds the planted 3-byte magic within the budget where the unguided run with the same seed does not" (sys: &System) {
    var no_dict := List[List[u8]].New(sys.arena)
    var no_seeds := List[CorpusSeed].New(sys.arena)
    cfg := GuideConfig(seed: 1, max_len: 64, guided: true)
    var guided := Guide.New(sys.arena, cfg, no_seeds.Items(), no_dict.Items()).Must()
    execs := RunMagic(sys.arena, mut guided, MagicBudget).Must()
    Assert(guided.findings.Len() == 1)
    f := &guided.findings[0]
    Assert(f.kind == ExecKind.Crash && f.input.Len() >= 3 && f.input[0] == 0x4C && f.input[1] == 0x55 && f.input[2] == 0x58)
    // Each run records its coverage count: both compares' ids were reached.
    Assert(guided.coverage == 2 && guided.Kept() >= 3)
    sys.Print("guided magic: found after {e} executions, coverage {c}, kept {k}\n", (e: execs, c: guided.coverage, k: guided.Kept())) else {}

    var unguided := Guide.New(sys.arena, GuideConfig(seed: 1, max_len: 64, guided: false), no_seeds.Items(), no_dict.Items()).Must()
    Assert(RunMagic(sys.arena, mut unguided, MagicBudget).Must() == MagicBudget)
    Assert(unguided.findings.Len() == 0 && unguided.Kept() == 1)
}

test "findings are deduplicated by signature and kind" (sys: &System) {
    var no_dict := List[List[u8]].New(sys.arena)
    var no_seeds := List[CorpusSeed].New(sys.arena)
    var g := Guide.New(sys.arena, GuideConfig(seed: 7, max_len: 16, guided: true), no_seeds.Items(), no_dict.Items()).Must()
    no_ids: [0]u32 = []
    g.Record(b"a" [..], ExecKind.Crash, "panic: x at a.mk:1:1", no_ids[..]).Must()
    g.Record(b"b" [..], ExecKind.Crash, "panic: x at a.mk:1:1", no_ids[..]).Must()
    g.Record(b"c" [..], ExecKind.Hang, "panic: x at a.mk:1:1", no_ids[..]).Must()
    g.Record(b"d" [..], ExecKind.Crash, "panic: y at a.mk:2:1", no_ids[..]).Must()
    Assert(g.findings.Len() == 3 && g.findings[0].hits == 2 && g.findings[0].input[0] == 0x61)
    Assert(g.execs == 4)
}

test "the loop hands out seeds first, then mutants up to a cap over 4,096 bytes" (sys: &System) {
    var big := List[u8].New(sys.arena)
    for i in 0..5000 {
        big.Push(Trunc[u8](i)).Must()
    }
    var seeds := List[CorpusSeed].New(sys.arena)
    seeds.Push(CorpusSeed(name: "big", data: big)).Must()
    var no_dict := List[List[u8]].New(sys.arena)
    var g := Guide.New(sys.arena, GuideConfig(seed: 3, max_len: 8192, guided: true), seeds.Items(), no_dict.Items()).Must()
    first := g.Next(sys.arena).Must()
    Assert(first.Len() == 5000 && first[4999] == Trunc[u8](4999))
    var over := 0
    for _ in 0..50 {
        m := g.Next(sys.arena).Must()
        Assert(m.Len() <= 8192)
        if m.Len() > 4096 {
            over += 1
        }
    }
    Assert(over > 0)
}

test "dictionaries, token mutation and crash signatures" (sys: &System) {
    dict := ParseDict(sys.arena, "# comment\nfunction\n\\x00\\xff\n\n\\\\n\n").Must()
    Assert(dict.Len() == 3 && dict[0].Len() == 8 && dict[1].Len() == 2 && dict[1][1] == 0xFF && dict[2].Len() == 2 && dict[2][0] == 92)
    var bad := false
    _ = ParseDict(sys.arena, "\\x4\n") else { bad = true }
    Assert(bad)
    t := InsertToken(sys.arena, b"abcd" [..], b"XY" [..], 5, 5).Must()
    Assert(t.Len() <= 5)
    var has_x := false
    for b in t.Items() {
        if b == 0x58 {
            has_x = true
        }
    }
    Assert(has_x)
    sig := CrashSignature(sys.arena, "octavian: crash record written\npanic: assert at targets/spectrum.mk:102:5\nbacktrace:\n", 101).Must()
    Assert(sig == "panic: assert at targets/spectrum.mk:102:5")
    Assert(CrashSignature(sys.arena, "", 3).Must() == "exit 3")
}
