// Why: Verifies `tools/diff/configs.txt` starts with `ray-fallback` and passes `--config=<name>` for every Octavian row.
// What: One `test` block parsing `tools/diff/configs.txt` and asserting required baseline/shape configurations.
// How: Locates `MK_VERSION` to find the repository root, parses `configs.txt` via `ParseTable`, and checks each row's `argv`.

import std.fs

test "configs.txt: ray-fallback first, every octavian row is --config=<its name>, L1's shapes present" (sys: &System) {
    a := sys.arena
    var text := ""
    for c in [".", "..", "../.."] {
        match fs.ReadText(a, sys.io, a.Fmt("{c}/tools/diff/configs.txt", (c)).Must()) {
            ok(t) {
                text = t
                break
            }
            err(_) {}
        }
    }
    Assert(text.Len() > 0)
    rows := ParseTable(a, text).Must()
    Assert(rows[0].name == "ray-fallback")
    for r in &rows {
        if r.kind == Kind.Octavian {
            Assert(r.argv.Len() == 2 && r.argv[0] == "./octavian_check.exe")
            Assert(r.argv[1] == a.Fmt("--config={n}", (n: r.name)).Must())
        }
    }
    for n in ["ray", "ray-match", "ray-t4", "ray-t4p", "ray-t6", "qjs"] {
        Assert(!Find(rows[..], n).IsNone())
    }
}
