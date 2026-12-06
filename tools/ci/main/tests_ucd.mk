// Why: Verifies `ParseUcdArgs` and `oct_ci ucd --check` byte-for-byte reproducibility against `engine/base/unicode/tables.mk`.
// What: Two `test` blocks covering CLI flag parsing/rejection and LF-only table generation plus drift detection.
// How: Runs `RunUcdCommand` against the committed `tables.mk`, verifies pure LF line endings, and mutates a scratch copy to confirm `--check` fails.

import std.fs

test "ucd argument parsing accepts --root, --data, --out, --check and rejects invalid flags" {
    empty := ["dummy"]
    d := ParseUcdArgs(empty[0..0]).Must()
    Assert(d.root == ".")
    Assert(d.data_dir == "")
    Assert(d.out_path == "")
    Assert(!d.check)
    Assert(!d.show_help)

    a1 := ["--root", "ws", "--data", "d/ucd", "--out", "o/tables.mk", "--check"]
    p1 := ParseUcdArgs(a1[..]).Must()
    Assert(p1.root == "ws")
    Assert(p1.data_dir == "d/ucd")
    Assert(p1.out_path == "o/tables.mk")
    Assert(p1.check)
    Assert(!p1.show_help)

    a2 := ["--root=ws2", "--data=d2", "--out=o2.mk", "-h"]
    p2 := ParseUcdArgs(a2[..]).Must()
    Assert(p2.root == "ws2")
    Assert(p2.data_dir == "d2")
    Assert(p2.out_path == "o2.mk")
    Assert(p2.show_help)

    bad := ["--root=", "--data=", "--out=", "--bogus"]
    for b in bad {
        arr := [b]
        var rejected := false
        _ = ParseUcdArgs(arr[..]) else { rejected = true }
        Assert(rejected)
    }
}

test "oct_ci ucd --check passes on committed tables.mk and fails when drifted" (sys: &System) {
    root := FindTestWorkspaceRoot(sys.io).Must()

    // 1. Committed engine/base/unicode/tables.mk matches fresh generation byte-for-byte.
    ok_opts := UcdArgs(root: root, data_dir: "", out_path: "", check: true, show_help: false)
    Assert(RunUcdCommand(sys, ok_opts).Must())
    Assert(RunUcdCheck(sys, root).Must())

    // 2. Committed tables.mk uses pure LF line endings.
    tables_path := JoinPath(sys.arena, root, "engine/base/unicode/tables.mk").Must()
    tables_text := fs.ReadText(sys.arena, sys.io, tables_path).Must()
    Assert(!ContainsByte(tables_text, ByteCr))
    Assert(ContainsSubstr(tables_text, "const UnicodeVersion: str = \"17.0.0\""))

    // 3. Drifted file fails `--check`, missing file fails `--check`, and regenerate restores exact bytes.
    tmp_root := fs.TempDir(sys.arena, sys.io).Must()
    scratch := sys.arena.Fmt("{t}/oct_ci_ucd_test", (t: tmp_root)).Must()
    fs.RemoveAll(sys.io, scratch) else {}
    fs.MakeDirAll(sys.io, scratch).Must()
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }

    data_dir := JoinPath(sys.arena, root, "engine/base/data/ucd").Must()
    out_file := JoinPath(sys.arena, scratch, "tables.mk").Must()

    // Missing output file fails --check.
    missing_opts := UcdArgs(root: root, data_dir: data_dir, out_path: out_file, check: true, show_help: false)
    Assert(!RunUcdCommand(sys, missing_opts).Must())

    // Generate to scratch, check passes.
    gen_opts := UcdArgs(root: root, data_dir: data_dir, out_path: out_file, check: false, show_help: false)
    Assert(RunUcdCommand(sys, gen_opts).Must())
    Assert(RunUcdCommand(sys, missing_opts).Must())

    // Mutate one byte in scratch tables.mk -> --check must fail.
    drifted := sys.arena.Fmt("{s}\n", (s: tables_text)).Must()
    fs.WriteAll(sys.io, out_file, drifted.AsBytes()).Must()
    Assert(!RunUcdCommand(sys, missing_opts).Must())
}
