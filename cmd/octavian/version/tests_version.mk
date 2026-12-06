// Why: Verifies that the stamped `MkCommit` and `MkBuild` constants match the expected 40-char SHA-1 and 16-char build-ID hex lengths.
// What: One `test` block checking `MkCommit.Len()` and `MkBuild.Len()`.
// How: Asserts exact string lengths directly on the constants exported by `version.mk`.

test "version constants stamped from MK_VERSION have valid hex lengths" {
    Assert(MkCommit.Len() == 40)
    Assert(MkBuild.Len() == 16)
}
