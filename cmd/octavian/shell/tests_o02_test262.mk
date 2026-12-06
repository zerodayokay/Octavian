// Why: Regression tests for `HarnessDir` on paths containing interior `test/` segments and `SameClusterOptions` sensitivity to `spectre_index_mask`.
// What: One `test` block exercising `HarnessDir` path resolution and `SameClusterOptions`.
// How: Checks suite-root `harness/` detection with both forward and backslash paths containing `built-ins/RegExp/prototype/test/`.

import octavian

test "O02 HarnessDir handles interior /test/ directories and SameClusterOptions checks spectre_index_mask" (sys: &System) {
    a := sys.arena

    // Interior /test/ directory (built-ins/RegExp/prototype/test/*) must resolve to the suite root's harness/.
    Assert(HarnessDir(a, "F:/LuxJs-ext/test262/test/built-ins/RegExp/prototype/test/S15.10.6.3_A1_T1.js").Must() == "F:/LuxJs-ext/test262/harness/")
    Assert(HarnessDir(a, "F:\\LuxJs-ext\\test262\\test\\built-ins\\RegExp\\prototype\\test\\name.js").Must() == "F:\\LuxJs-ext\\test262\\harness/")

    // Both an outer ancestor /test/ AND an interior /test/ directory must still resolve to the Test262 suite root!
    Assert(HarnessDir(a, "/tmp/test/test262/test/built-ins/RegExp/prototype/test/not-a-constructor.js").Must() == "/tmp/test/test262/harness/")
    Assert(HarnessDir(a, "/tmp/test/test262/test/language/expressions/test/x.js").Must() == "/tmp/test/test262/harness/")
    Assert(HarnessDir(a, "/repo/test/annexB/built-ins/RegExp/prototype/test/y.js").Must() == "/repo/harness/")

    // Synthetic paths without standard Test262 suite subdirs fall back cleanly to the first test/ component.
    Assert(HarnessDir(a, "/tmp/scratch/test/a.js").Must() == "/tmp/scratch/harness/")
    Assert(HarnessDir(a, "test/a.js").Must() == "harness/")
    Assert(HarnessDir(a, "a.js").Must() == "harness/")

    // SameClusterOptions must detect spectre_index_mask differences.
    var o1 := octavian.ClusterOptions.Default()
    var o2 := octavian.ClusterOptions.Default()
    Assert(SameClusterOptions(&o1, &o2))
    o2.spectre_index_mask = !o1.spectre_index_mask
    Assert(!SameClusterOptions(&o1, &o2))
}
