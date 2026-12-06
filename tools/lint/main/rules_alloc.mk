// Why: Enforces the `custom-alloc` rule forbidding custom `Alloc` construction outside `oct_heap`.
// What: `MemAllocBuilders`, `CoreAllocBuilders`, `AllocWhat`, `AllocFix`, and `CheckCustomAllocFile`.
// How: Scans non-`oct_heap` files for `std.mem.Custom`, `AllocTable`, or `std.core.MakeAlloc` calls via their imported module aliases.

// The names that build an Alloc: std.mem's `Custom` over an `AllocTable`, and
// std.core's `MakeAlloc` and `AllocTable` under them; Alloc's own fields are
// not exported (:36-39), so no other code can build one. Each is matched through the name the file binds its module
// to (`mem.Custom`, or `m.Custom` after `import m = std.mem`). std's ready-made allocators (`FixedHeap`, `Limit`,
// ...) hand out an Alloc std built, so using one builds nothing.
const MemAllocBuilders: [2]str = ["Custom", "AllocTable"]
const CoreAllocBuilders: [2]str = ["MakeAlloc", "AllocTable"]
const AllocWhat: str = "CS16: builds an Alloc outside oct_heap"
const AllocFix: str = "run over the Alloc oct_heap builds"

// Rule `custom-alloc`: `mem.Custom` is allowed only in `oct_heap`, and no other module builds an
// Alloc. Every member's files are read, tests included.
CheckCustomAllocFile(a: &Arena into findings, sf: &SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    if sf.member == "oct_heap" {
        return
    }
    text := sf.text
    if FindSub(text, ".Custom", 0) < 0 && FindSub(text, "AllocTable", 0) < 0 && FindSub(text, "MakeAlloc", 0) < 0 {
        return
    }
    mem_q := ImportedAs(text, "std.mem")
    core_q := ImportedAs(text, "std.core")
    var pos := 0
    var ln := 0
    for pos < text.Len() {
        end := LineEnd(text, pos)
        code := StripLineComment(LineAt(text, pos, end))
        pos = end + 1
        ln += 1
        try ReportQualified(a, sf, ln, code, mem_q, MemAllocBuilders[..], "custom-alloc", AllocWhat, AllocFix, findings)
        try ReportQualified(a, sf, ln, code, core_q, CoreAllocBuilders[..], "custom-alloc", AllocWhat, AllocFix, findings)
    }
}
