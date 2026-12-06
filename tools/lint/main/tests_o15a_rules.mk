// Why: Tests the `shared-mem`, `fn-from-addr`, `filter-budget`, `glint-emitters`, and `fuzz-surfaces` lint rules.
// What: `MakeRuleSf` and five `test` blocks covering planted violations and clean cases.
// How: Builds in-memory `SourceFile` fixtures and query JSON inputs to verify each rule's diagnostics and allow-lists.

MakeRuleSf(member: str, member_dir: str, mod_dir: str, rel_path: str, is_test: bool, text: str): SourceFile {
    return SourceFile(
        member: member,
        member_dir: member_dir,
        layer: "1",
        mod_dir: mod_dir,
        rel_path: rel_path,
        file_name: rel_path,
        is_test: is_test,
        is_stub: false,
        is_perimeter: false,
        text: text,
    )
}

test "O15A shared-mem: allows DataView SharedBytes and rejects raw R/W, multi-byte Atomic, and external bypasses" (sys: &System) {
    a := sys.arena
    var parse_f := List[Finding].New(a)
    allowed := try ParseSharedMemAllowed(a, "oct_heap.shared_mem.DataView | single view\n", mut parse_f)
    Assert(parse_f.Len() == 0 && allowed.Len() == 1)

    // Clean DataView + SharedBytes accessor passes.
    good := MakeRuleSf("oct_heap", "engine/heap", "shared_mem", "engine/heap/shared_mem/shared_mem.mk", false,
        "DataView(c: &cage.Cage): atomic.SharedBytes from c {\n    unsafe \"invariant: ok; established by: ok\" {\n        bytes := raw.Slice[atomic.Atomic[u8]](raw.FromAddr[atomic.Atomic[u8]](Trunc[uint](c.DataBase())), 8)\n        return atomic.SharedBytes.FromAtomic(bytes)\n    }\n}\nexport Load32(c: &cage.Cage, off: u64): u32 {\n    return DataView(c).Load32(0, atomic.Unordered)\n}\n")
    var f_good := List[Finding].New(a)
    try CheckSharedMemFile(a, &good, allowed.Items(), mut f_good)
    Assert(f_good.Len() == 0)

    // Planted raw.Read + Atomic[u32] + unlisted unsafe inside shared_mem fail.
    bad_in := MakeRuleSf("oct_heap", "engine/heap", "shared_mem", "engine/heap/shared_mem/access.mk", false,
        "export Sneaky(p: *u32): u32 {\n    unsafe \"invariant: bad; established by: bad\" {\n        x := raw.Read[u32](p)\n        var a := Atomic[u32].New(x)\n        return a.Load(atomic.Relaxed)\n    }\n}\n")
    var f_in := List[Finding].New(a)
    try CheckSharedMemFile(a, &bad_in, allowed.Items(), mut f_in)
    Assert(f_in.Len() >= 3)

    // Planted external SharedBytes.FromAtomic and .DataBase() bypass fail.
    bad_out := MakeRuleSf("oct_exec", "engine/exec", "runtime", "engine/exec/runtime/foo.mk", false,
        "Bad(c: &cage.Cage): u64 {\n    _ = atomic.SharedBytes.FromAtomic(b)\n    return c.DataBase()\n}\n")
    var f_out := List[Finding].New(a)
    try CheckSharedMemFile(a, &bad_out, allowed.Items(), mut f_out)
    Assert(f_out.Len() == 2)
}

test "O15A fn-from-addr: allows CS45 perimeter modules and rejects all others" (sys: &System) {
    a := sys.arena
    src := "Call(addr: uint): i32 {\n    f := raw.FnFromAddr[fn(): i32](addr)\n    return f()\n}\n"

    for allowed_pair in [(m: "oct_jit", d: "rt"), (m: "oct_platform", d: "vm"), (m: "oct_platform", d: "native"), (m: "oct_capi", d: "capi")] {
        sf := MakeRuleSf(allowed_pair.m, "engine", allowed_pair.d, "ok.mk", false, src)
        var fs := List[Finding].New(a)
        try CheckFnFromAddrFile(a, &sf, mut fs)
        Assert(fs.Len() == 0)
    }

    bad_sf := MakeRuleSf("oct_exec", "engine/exec", "runtime", "engine/exec/runtime/bad.mk", false, src)
    var f_bad := List[Finding].New(a)
    try CheckFnFromAddrFile(a, &bad_sf, mut f_bad)
    Assert(f_bad.Len() == 1 && f_bad[0].rule == FnFromAddrRule)

    // Comments and string literals are ignored.
    cmt_sf := MakeRuleSf("oct_exec", "engine/exec", "runtime", "engine/exec/runtime/ok.mk", false,
        "// raw.FnFromAddr in comment\nconst S: str = \"raw.FnFromAddr\"\n")
    var f_cmt := List[Finding].New(a)
    try CheckFnFromAddrFile(a, &cmt_sf, mut f_cmt)
    Assert(f_cmt.Len() == 0)
}

test "O15A filter-budget: rejects locks/allocs in filter helpers and unbounded/allocating query JSON" (sys: &System) {
    a := sys.arena
    // Clean filter + helper; ClaimLock inside InstallFilter (unreachable from Filter) is allowed.
    ok_src := "export InstallFilter() {\n    var g := ClaimLock.Lock()\n    defer g.Unlock()\n    _ = runtime.AddFaultFilter(Filter)\n}\nFilter(c: &runtime.FaultContext): runtime.FaultAction {\n    Helper()\n    return runtime.FaultAction.Pass\n}\nHelper() {\n    _ = 1\n}\n"
    ok_sf := MakeRuleSf("oct_platform", "engine/platform", "fault", "engine/platform/fault/filter.mk", false, ok_src)
    var f_ok := List[Finding].New(a)
    try CheckFilterBudgetFile(a, &ok_sf, mut f_ok)
    Assert(f_ok.Len() == 0)

    // Planted ClaimLock.Lock() inside a helper reachable from Filter must fail.
    bad_src := "export InstallFilter() {\n    _ = runtime.AddFaultFilter(Filter)\n}\nFilter(c: &runtime.FaultContext): runtime.FaultAction {\n    BadHelper()\n    return runtime.FaultAction.Pass\n}\nBadHelper() {\n    var g := ClaimLock.Lock()\n    defer g.Unlock()\n}\n"
    bad_sf := MakeRuleSf("oct_platform", "engine/platform", "fault", "engine/platform/fault/filter.mk", false, bad_src)
    var f_bad := List[Finding].New(a)
    try CheckFilterBudgetFile(a, &bad_sf, mut f_bad)
    Assert(f_bad.Len() >= 2)

    // Query JSON checks: clean passes, allocating or unbounded/over-8KiB stack fails.
    ok_allocs := "{\"found\":true,\"answer\":[\"none: no chain of direct calls reaches an Arena\"]}"
    ok_stack := "{\"found\":true,\"answer\":[\"bounded: no recursion and no indirect call\",\"max stack: 2048 bytes\"]}"
    var fj_ok := List[Finding].New(a)
    try CheckFilterBudgetJson(a, "engine/platform/fault/filter.mk", "Filter", ok_allocs, ok_stack, mut fj_ok)
    Assert(fj_ok.Len() == 0)

    bad_allocs := "{\"found\":true,\"answer\":[\"reaches Arena.Alloc via Filter -> Bad\"]}"
    bad_stack := "{\"found\":true,\"answer\":[\"unbounded: recursive call Filter -> Filter\",\"max stack: 16384 bytes\"]}"
    var fj_bad := List[Finding].New(a)
    try CheckFilterBudgetJson(a, "engine/platform/fault/filter.mk", "Filter", bad_allocs, bad_stack, mut fj_bad)
    Assert(fj_bad.Len() == 3)
}

test "O15A glint-emitters: rejects direct rt.Generic*, masm_x64, reserved regs, dangling Defer, and unguarded element ops" (sys: &System) {
    a := sys.arena
    ok_src := "import masm\nexport GoodEmit(g: mut masm.Glint, args: masm.Operands) {\n    d := g.Defer(1, &args)\n    g.GuardObjectCagePtr(masm.Gpr.Rsi, masm.Gpr.Rsi, masm.Gpr.R8, d.entry)\n    g.GuardElementsAnyStore(masm.Gpr.Rsi, masm.Gpr.Rsi, masm.Gpr.R8, d.entry)\n    g.LoadElementTagged(masm.Gpr.R9, masm.Gpr.Rsi, masm.Gpr.Rax, masm.Gpr.Rdx, masm.Gpr.R8, masm.Gpr.Rcx, d.entry)\n    g.Bind(d.resume)\n}\n"
    ok_sf := MakeRuleSf("oct_jit", "engine/jit", "glint", "engine/jit/glint/spectre.mk", false, ok_src)
    var f_ok := List[Finding].New(a)
    try CheckGlintEmittersFile(a, &ok_sf, mut f_ok)
    Assert(f_ok.Len() == 0)

    bad_src := "import masm_x64\nexport BadEmit(g: mut masm.Glint, args: masm.Operands) {\n    _ = rt.GenericAdd\n    d := g.Defer(1, &args)\n    g.LoadCell(masm.Gpr.R15, args.cell[0])\n    g.LoadElementTagged(masm.Gpr.R9, masm.Gpr.Rsi, masm.Gpr.Rax, masm.Gpr.Rdx, masm.Gpr.R8, masm.Gpr.Rcx, d.entry)\n}\n"
    bad_sf := MakeRuleSf("oct_jit", "engine/jit", "glint", "engine/jit/glint/bad.mk", false, bad_src)
    var f_bad := List[Finding].New(a)
    try CheckGlintEmittersFile(a, &bad_sf, mut f_bad)
    // Expect findings for: masm_x64 import, rt.GenericAdd, Gpr.R15, unguarded LoadElementTagged, and missing Bind.
    Assert(f_bad.Len() == 5)
}

test "O15A fuzz-surfaces: accepts pure fn([]u8) fuzz entry and rejects Io/fs/Must in fuzz entry" (sys: &System) {
    a := sys.arena
    good_files := [
        MakeRuleSf("oct_base", "engine/base", "coll", "engine/base/coll/fuzz.mk", false,
            "export FuzzGood(data: []u8) {\n    if data.Len() == 0 { return }\n}\n"),
        MakeRuleSf("oct_base", "engine/base", "coll", "engine/base/coll/tests_coll.mk", true,
            "test \"good\" {\n    testing.Fuzz(FuzzGood)\n}\n"),
    ]
    var f_ok := List[Finding].New(a)
    try CheckFuzzEntryFn(a, "oct_base", "coll", "FuzzGood", "engine/base/coll/tests_coll.mk", 2, good_files[..], mut f_ok)
    Assert(f_ok.Len() == 0)

    bad_files := [
        MakeRuleSf("oct_base", "engine/base", "coll", "engine/base/coll/fuzz.mk", false,
            "export FuzzBad(io: Io, data: []u8) {\n    _ = fs.ReadText(a, io, \"x\").Must()\n}\n"),
    ]
    var f_bad := List[Finding].New(a)
    try CheckFuzzEntryFn(a, "oct_base", "coll", "FuzzBad", "engine/base/coll/tests_coll.mk", 2, bad_files[..], mut f_bad)
    Assert(f_bad.Len() >= 3)
}
