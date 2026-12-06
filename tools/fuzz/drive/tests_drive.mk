// Why: Tests target registry parsing, stack-audit JSON checks, corpus loading, and deterministic byte mutation/splicing.
// What: `FindWorkspaceRoot` and three `test` blocks covering `ParseTargetsTxt`, `ParseStackAuditTxt`, `VerifyStackQueryJson`, `MutateBytes`, and `SpliceBytes`.
// How: Validates live workspace registry files alongside synthetic positive/negative fixtures and verifies determinism above 4 KiB.

import std.fs

FindWorkspaceRoot(io: Io): ?str {
    cands := [".", "..", "../.."]
    for c in cands {
        probe := if c == "." { "tools/fuzz/targets.txt" } else if c == ".." { "../tools/fuzz/targets.txt" } else { "../../tools/fuzz/targets.txt" }
        match fs.Stat(io, probe) {
            ok(_) { return some(c) }
            err(_) {}
        }
    }
    return none
}

test "ParseTargetsTxt and ParseStackAuditTxt validate schema, uniqueness, and workspace files" (sys: &System) {
    Assert(Layer() == 1)

    root := FindWorkspaceRoot(sys.io).Must()
    tpath := if root == "." { "tools/fuzz/targets.txt" } else { sys.arena.Fmt("{r}/tools/fuzz/targets.txt", (r: root)).Must() }
    apath := if root == "." { "tools/fuzz/stack-audit.txt" } else { sys.arena.Fmt("{r}/tools/fuzz/stack-audit.txt", (r: root)).Must() }

    t_text := fs.ReadText(sys.arena, sys.io, tpath).Must()
    a_text := fs.ReadText(sys.arena, sys.io, apath).Must()

    targets := ParseTargetsTxt(sys.arena, t_text).Must()
    audits := ParseStackAuditTxt(sys.arena, a_text).Must()
    Assert(targets.Len() >= 7)

    // Both coll and boxing must be active and have matching audit rows & non-empty corpora.
    coll_tgt := FindTarget(targets.Items(), "coll").Must()
    Assert(coll_tgt.status == TargetStatus.Active && coll_tgt.fuzz_fn == "FuzzColl")
    Assert(FindAuditRow(audits.Items(), "coll").IsSome())

    box_tgt := FindTarget(targets.Items(), "boxing").Must()
    Assert(box_tgt.status == TargetStatus.Active && box_tgt.fuzz_fn == "FuzzBoxing")
    Assert(FindAuditRow(audits.Items(), "boxing").IsSome())

    coll_corpus := if root == "." { coll_tgt.corpus_dir } else { sys.arena.Fmt("{r}/{c}", (r: root, c: coll_tgt.corpus_dir)).Must() }
    seeds := LoadCorpusSeeds(sys.arena, sys.io, coll_corpus).Must()
    Assert(seeds.Len() >= 1)

    // Duplicate target rejected.
    dup_txt := "coll | engine/base | coll | FuzzColl | coll | engine/base/testdata/fuzz/coll | L1 | L1-08 | active\ncoll | engine/base | coll | FuzzColl | coll | engine/base/testdata/fuzz/coll | L1 | L1-08 | active\n"
    var dup_err := false
    _ = ParseTargetsTxt(sys.arena, dup_txt) else { dup_err = true }
    Assert(dup_err)

    // Bad status rejected.
    bad_st := "coll | engine/base | coll | FuzzColl | coll | engine/base/testdata/fuzz/coll | L1 | L1-08 | unknown\n"
    var st_err := false
    _ = ParseTargetsTxt(sys.arena, bad_st) else { st_err = true }
    Assert(st_err)
}

test "VerifyStackQueryJson checks bounded, audited, recursion, and frame limits" (sys: &System) {
    ok_bounded := "{\"query\":\"stack\",\"subject\":\"word.FuzzBoxing\",\"found\":true,\"answer\":[\"bounded: no recursion and no indirect call in the 29 function(s) FuzzBoxing reaches\",\"deepest direct chain: 5 frame(s): FuzzBoxing -> Box\"],\"truncated\":0}"
    Assert(VerifyStackQueryJson(sys.arena, ok_bounded, "bounded", 5).Must() == 5)

    ok_audited := "{\"query\":\"stack\",\"subject\":\"coll.FuzzColl\",\"found\":true,\"answer\":[\"no static bound: 64 indirect call(s)\",\"deepest direct chain: 9 frame(s): FuzzColl -> MixU32\"],\"truncated\":0}"
    Assert(VerifyStackQueryJson(sys.arena, ok_audited, "audited", 9).Must() == 9)

    // Indirect call fails when bound_kind is strictly `bounded`.
    var indirect_fail := false
    _ = VerifyStackQueryJson(sys.arena, ok_audited, "bounded", 9) else { indirect_fail = true }
    Assert(indirect_fail)

    // Helper symbol containing 'Cycle' in direct chain must not false-positive.
    ok_cycle_name := "{\"query\":\"stack\",\"subject\":\"word.FuzzBoxing\",\"found\":true,\"answer\":[\"bounded: no recursion and no indirect call\",\"deepest direct chain: 3 frame(s): FuzzBoxing -> CheckCycle\"],\"truncated\":0}"
    Assert(VerifyStackQueryJson(sys.arena, ok_cycle_name, "bounded", 5).Must() == 3)

    // Real mk query stack recursion format fails.
    bad_rec := "{\"query\":\"stack\",\"subject\":\"x\",\"found\":true,\"answer\":[\"no static bound: recursion x -> x\"],\"truncated\":0}"
    var rec_fail := false
    _ = VerifyStackQueryJson(sys.arena, bad_rec, "audited", 10) else { rec_fail = true }
    Assert(rec_fail)

    // Exceeding max_frames fails.
    var cap_fail := false
    _ = VerifyStackQueryJson(sys.arena, ok_bounded, "bounded", 4) else { cap_fail = true }
    Assert(cap_fail)
}

test "MutateBytes and SpliceBytes handle inputs above 4096 bytes deterministically (AES S38)" (sys: &System) {
    var big := List[u8].New(sys.arena)
    for i in 0..5000 {
        big.Push(Trunc[u8](i & 0xFF)).Must()
    }
    m1 := MutateBytes(sys.arena, big.Items(), 12345, 8192).Must()
    m2 := MutateBytes(sys.arena, big.Items(), 12345, 8192).Must()
    Assert(m1.Len() == m2.Len() && m1.Len() > 4096)
    for i in 0..m1.Len() {
        Assert(m1.Items()[i] == m2.Items()[i])
    }

    spliced := SpliceBytes(sys.arena, big.Items(), big.Items(), 99, 6000).Must()
    Assert(spliced.Len() > 0 && spliced.Len() <= 6000)
}
