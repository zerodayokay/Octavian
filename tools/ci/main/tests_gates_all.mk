// Why: Verifies `tools/ci/gates.txt`, `ParseVerifyArgs`, `GateSelected`, and `CheckAllGatesLog` across G1..G9 gate records.
// What: `GoodExtendedT1Tail` and three `test` blocks covering committed `gates.txt`, CLI option parsing, and planted G4/G5/G7/G8 log failures.
// How: Reads `tools/ci/gates.txt` from the workspace root and mutates `GoodExtendedT1Tail` records to test failure detection.

import std.fs

const GoodExtendedT1Tail: str = "cagetest | T1 | default | 7 | 0\ncagetest | T1 | ray | 7 | 0\ncagetest | T1 | ray-fallback | 7 | 0\ncagetest | T1 | lockdown | 7 | 0\nhelios_rules | ok | 120\nprotosim | ok | 12\nfuzz_replay | 25 | 290 | 0\nperimeter | 92 | 92\nlint | 0\nabi | ok | ok\ndocs | readme | ok\ndocs | doc_index | ok\ndocs | test262_scope | ok\n"

test "O15B committed tools/ci/gates.txt wires all G1..G9 gates with zero CheckGatesTxt findings at L8" (sys: &System) {
    a := sys.arena
    root := FindTestWorkspaceRoot(sys.io).Must()
    text := fs.ReadText(a, sys.io, JoinPath(a, root, "tools/ci/gates.txt").Must()).Must()
    findings := CheckGatesTxt(a, text, "L8").Must()
    Assert(findings.Len() == 0)
    for g in ["G1", "G2", "G3", "G4", "G5", "G6", "G7", "G8", "G9"] {
        Assert(ContainsSub(text, g))
    }
}

test "O15B ParseVerifyArgs and GateSelected handle all G1..G8 options and reject malformed flags" {
    a1 := ["--root", "R", "--bins", "B", "--tier=T2", "--gates=G1,G4,G8", "--release"]
    p := ParseVerifyArgs(a1[..]).Must()
    Assert(p.root == "R" && p.bins == "B" && p.tier == "T2" && p.gates_csv == "G1,G4,G8" && p.include_release)
    Assert(GateSelected(p.gates_csv, "G1") && GateSelected(p.gates_csv, "G4") && GateSelected(p.gates_csv, "G8"))
    Assert(!GateSelected(p.gates_csv, "G2") && !GateSelected(p.gates_csv, "G7"))
    Assert(GateSelected("all", "G6"))

    for bad in ["--tier=T9", "--root=", "--bins=", "--gates=", "--bogus"] {
        arr := [bad]
        var rej := false
        _ = ParseVerifyArgs(arr[..]) else { rej = true }
        Assert(rej)
    }
}

test "O15B CheckAllGatesLog passes clean G1..G9 extended log and catches planted faults in every gate G4/G5/G7/G8" (sys: &System) {
    a := sys.arena
    full := a.Fmt("{g}{e}", (g: GoodT1Log, e: GoodExtendedT1Tail)).Must()
    Assert(CheckAllGatesLog(a, full, "T1", "L3").Must().Len() == 0)

    // Planted G4 fault (helios_rules failed).
    bad_g4 := Planted(a, full, "helios_rules | ok | 120", "helios_rules | fail | 120")
    f4 := CheckAllGatesLog(a, bad_g4, "T1", "L3").Must()
    Assert(f4.Len() == 1 && f4[0].check == "G4")

    // Planted G5 fault (< 18 fuzz targets replayed or findings > 0).
    bad_g5 := Planted(a, full, "fuzz_replay | 25 | 290 | 0", "fuzz_replay | 12 | 290 | 0")
    f5 := CheckAllGatesLog(a, bad_g5, "T1", "L3").Must()
    Assert(f5.Len() == 1 && f5[0].check == "G5")

    // Planted G7 fault (unsafe count exceeds ceiling 92).
    bad_g7 := Planted(a, full, "perimeter | 92 | 92", "perimeter | 93 | 92")
    f7 := CheckAllGatesLog(a, bad_g7, "T1", "L3").Must()
    Assert(f7.Len() == 1 && f7[0].check == "G7")

    // Planted G8 fault (C ABI header check failed + missing test262_scope).
    bad_g8 := Planted(a, full, "abi | ok | ok", "abi | fail | ok")
    f8 := CheckAllGatesLog(a, bad_g8, "T1", "L3").Must()
    Assert(f8.Len() == 1 && f8[0].check == "G8")

    bad_doc := Planted(a, full, "docs | test262_scope | ok\n", "")
    f_doc := CheckAllGatesLog(a, bad_doc, "T1", "L3").Must()
    Assert(f_doc.Len() == 1 && f_doc[0].check == "G8")
}
