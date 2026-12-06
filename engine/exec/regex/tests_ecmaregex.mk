// Why: Verifies that the `ecmaregex` kit dependency builds and executes cleanly via `MK_KITS`.
// What: `test "regex: ecmaregex kit dependency compiles and matches via MK_KITS"`.
// How: Compiles a simple pattern with `ecmaregex.Compile` and checks `Test` and `Exec` results.

import ecmaregex

test "regex: ecmaregex kit dependency compiles and matches via MK_KITS" (sys: &System) {
    re := ecmaregex.Compile(sys.arena, "^([a-z]+)-([0-9]+)$", "").Must()
    Assert(re.CaptureCount() == 2)
    Assert(re.Test(sys.arena, "octavian-2025").Must())
    Assert(!re.Test(sys.arena, "OCTAVIAN-2025").Must())
    m := re.Exec(sys.arena, "octavian-2025", 0).Must().Must()
    Assert(m.start == 0 && m.end == 13)
}
