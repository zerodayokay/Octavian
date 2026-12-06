// Why: the string module's registered InstanceTypeDesc rows must match actual flat, thin, and breadcrumb index cell sizes during heap walks.
// What: StringTypes, WalkSize, WalkStrings, and tests checking layout descriptor sizes and full heap walks.
// How: populates an InstanceTypeTable with cell and string rows and verifies heap walks across flat, thin, index, and atom cells.

import cell
import oct_heap.cx
import oct_heap.trusted
import oct_heap.walk
import oct_platform.vm

// Verifies the instance-type rows `oct_object.string` registers: each sizes its cells as the constructors
// allocate them, and a heap walk sizes real flat, thin and index cells by them.

/// The instance-type table of a heap that holds strings: `oct_object.cell`'s rows and this module's.
StringTypes(): vm.Error!trusted.InstanceTypeTable {
    var types := try trusted.InstanceTypeTable.NewDefault()
    onerr types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try RegisterTypes(mut types)
    return types
}

/// The size the walk gives a cell of layout `d` whose count field reads `count` (O1).
WalkSize(d: &trusted.InstanceTypeDesc, count: u32): u64 {
    // A count the layout refuses has no size: all-ones, which no constructor's size equals.
    var_bytes := d.VarBytes(count) else {
        return 0xFFFF_FFFF_FFFF_FFFF
    }
    return d.CellSize(0) +% var_bytes
}

test "strings Q5, heap-access: the string rows size flat, thin and index cells as their constructors do (O1)" {
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    // The three ids are this module's alone: `cell`'s table leaves each free, so registering them replaces no other
    // owner's row (`Register` overwrites silently, so a row two modules wrote would depend on their order).
    for id in [cell.InstanceInternalStringFlat, cell.InstanceInternalStringThin, InstanceInternalStringIndex] {
        Assert(!types.Get(id).IsValid())
    }
    try RegisterTypes(mut types)
    flat := types.Get(cell.InstanceInternalStringFlat)
    thin := types.Get(cell.InstanceInternalStringThin)
    crumbs := types.Get(InstanceInternalStringIndex)
    // A flat string: 24 bytes and its bytes padded to 8, at least 32, from the byte length at 16.
    for n in [0, 1, 7, 8, 9, 16, 17, 100, 4093] {
        Assert(WalkSize(&flat, Trunc[u32](n)) == FlatCellSize(Cast[u64](n)))
    }
    // A thin string is the size it kept, from word 3 (OS6); a size word that is no cell is refused.
    for kept in [32, 40, 72, 4096] {
        Assert(WalkSize(&thin, Trunc[u32](kept)) == Cast[u64](kept))
    }
    Assert(thin.VarBytes(36).IsNone() && thin.VarBytes(24).IsNone())
    // The breadcrumb index: its entry-word count at 8 (T13).
    for units in [65, 300, 4096] {
        n := CrumbCount(Cast[u64](units))
        Assert(WalkSize(&crumbs, Trunc[u32]((n + 1) >> 1)) == IndexCellSize(n))
    }
    // The fixed forms stay `oct_object.cell`'s.
    Assert(types.Get(cell.InstanceInternalStringRope).CellSize(0) == FixedCellBytes)
    Assert(types.Get(cell.InstanceInternalStringSlice).CellSize(0) == FixedCellBytes)
}

/// Walks `h`'s heap with `types` (no shapes: strings are internal layouts).
WalkStrings(a: &Arena, h: &StrHeap, types: &trusted.InstanceTypeTable): vm.Error!walk.Report {
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    top := Trunc[u32]((u64(h.agent_cx.alloc_top) -% h.c.ObjBase()) >> 3)
    v := walk.HeapView(c: h.c, bt: &*h.bt, shapes: &shapes, types: types, open_top: top, open_block: top >> 12)
    hooks := cx.NoVerifyHooks
    return try walk.Walk(a, &v, &hooks)
}

WalkFormsBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    var bytes: [4096]u8 = [0; 4096]
    var ref: [1024]u16 = [0; 1024]
    // A short flat string (32 bytes), and a mixed one indexed past its first stride, so it keeps a breadcrumb index.
    _ = try h.NewFlat(bytes[0..0])
    k := MixedText(200, mut bytes[0..4096], mut ref[0..1024])
    mixed := try h.NewFlat(bytes[0..k])
    ck.That(UnitIs(try h.CharCodeAt(mixed, 150), ref[150]))
    ck.That((h.Cells().Flags(mixed) & FlagHasIndex) != 0)
    // A rope flattened in place: the rope's 32-byte cell turns thin (T6).
    for i in 0..40 {
        bytes[i] = 0x61 +% Trunc[u8](i % 26)
    }
    left := try h.NewFlat(bytes[0..20])
    right := try h.NewFlat(bytes[20..40])
    rope := try h.Concat(left, right)
    _ = try h.Flatten(rope)
    // An interned private original turns thin and keeps its 64-byte cell (T14, OS6): only word 3 sizes it.
    big := try h.NewFlat(bytes[0..40])
    atom := try h.Intern(env.atoms, big)
    cl := h.Cells()
    ck.That(cl.Form(rope) == FormThin && cl.Form(big) == FormThin && cl.Word3(big) == 64 && atom != big)

    var types := try StringTypes()
    defer types.Release()
    clean := try WalkStrings(a, &*h, &types)
    ck.That(clean.Ok() && clean.cells >= 9)

    // Without this module's rows the walk cannot size them: a flat or thin cell's layout is unknown (O1).
    var cell_only := try trusted.InstanceTypeTable.NewDefault()
    defer cell_only.Release()
    try cell.PopulateInstanceTypeTable(mut cell_only)
    ck.That(!(try WalkStrings(a, &*h, &cell_only)).Ok())
}

test "strings Q5, heap-access: HV1's walk sizes a heap of flat, thin, index and atom cells by the string rows" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, WalkFormsBody))
}
