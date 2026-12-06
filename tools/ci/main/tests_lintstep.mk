// Why: Verifies `T1LintCmd` constructs the `oct_lint --baseline` invocation targeting the committed lint baseline.
// What: One `test` block asserting the argument vector produced by `T1LintCmd` and confirming `CarriedLintBaseline` exists in the workspace root.
// How: Resolves the workspace root with `FindTestWorkspaceRoot` and checks `fs.Stat` on `CarriedLintBaseline`.

import std.fs

test "t1's oct_lint step runs the dev oct_lint against the committed carried baseline" (sys: &System) {
    cmd := T1LintCmd(sys.arena, "scratch/dev").Must()
    Assert(cmd[0] == "scratch/dev/oct_lint.exe" && cmd[1] == "--baseline" && cmd[2] == CarriedLintBaseline)
    // The step runs from the workspace root, where the committed carried baseline file exists (now 0 raw-across-collect!).
    root := FindTestWorkspaceRoot(sys.io).Must()
    text := fs.ReadText(sys.arena, sys.io, JoinPath(sys.arena, root, CarriedLintBaseline).Must()).Must()
    Assert(ContainsSub(text, "# oct_lint"))
}
