// Why: closure cells, function capture layouts, capture blocks, module binding cells, DynEnv chains, and function state lookups must satisfy layout and heap-walk invariants.
// What: tests covering variable capture counts 0..16, TDZ cell behavior, overflow capture lists, module live bindings, DynEnv validation failures, and FnStateTable reads.
// How: uses WithEnv and WalkWith to verify both valid allocations and planted corruptions in DynEnv cells and CaptureList sizing.

import cell
import elements
import oct_heap.cage
import oct_heap.cx
import oct_heap.trusted
import oct_heap.walk
import oct_heap.word

/// CL1's sizes for k = 0 to 16: each function cell has the size its instance type's row gives (the fixed words plus k
/// capture words, O1), a property slot follows the captures (O7), every field reads back, and HV1-lite's walk sizes
/// every cell as allocated (a size mismatch or a start bit inside a cell would fail it).
SizesBody(env: mut Env, ck: mut Checks) {
    desc := env.types.Get(cell.InstanceFunction)
    var made: [17]u32 = [0; 17]
    var caps: [16]word.Value = [0; 16]
    for k in 0..17 {
        ku := Trunc[u32](Cast[u64](k))
        var_bytes := desc.VarBytes(ku) else { 0 }
        ck.That(FunctionCellSize(ku, 0) == desc.CellSize(0) +% var_bytes && FunctionCellSize(ku, 0) == 40 +% 8 *% u64(ku))
        ck.That(cell.InlineSlotOffset(FunctionInternalWords(ku), 0) == CaptureOffset(ku))
        for j in 0..k {
            caps[j] = word.BoxInt32(Trunc[i32](Cast[i64](k * 100 + j)))
        }
        f := Function(mut *env, 1000 +% ku, caps[0..k], 1)
        made[k] = f
        ck.That(f != 0 && FunctionIndex(&*env.h, f) == 1000 +% ku && CaptureCount(&*env.h, f) == ku)
        ck.That(HomeObject(&*env.h, f) == word.Undefined)
        for j in 0..k {
            ck.That(LoadCapture(&*env.h, f, ku, Trunc[u32](Cast[u64](j))) == caps[j])
        }
    }
    ck.That(WalksClean(&*env))
    // A capture count one larger than the cell's makes the walk size it past its end.
    sz := FunctionCellSize(16, 1)
    ck.That(env.h.StoreRaw64(made[16], sz, OffCaptureCount, 17))
    hooks := cx.NoVerifyHooks
    r := WalkWith(&*env, &hooks) else {
        ck.That(false)
        return
    }
    ck.That(!r.Ok())
    ck.That(env.h.StoreRaw64(made[16], sz, OffCaptureCount, 16) && WalksClean(&*env))
    // The home object is an object or `undefined` (CL1); any other word is refused before anything is allocated.
    o := Ordinary(mut *env)
    sid := Root(&*env, cell.InstanceFunction, FunctionInternalWords(0), 0) else {
        ck.That(false)
        return
    }
    rec := env.ss.GetShape(sid)
    home := word.EncodeObjectUnchecked(o)
    hf := NewFunction(mut *env.h, sid, &rec, 5, home, NoSlots[..]) else { 0 }
    ck.That(o != 0 && hf != 0 && HomeObject(&*env.h, hf) == home && WalksClean(&*env))
    ck.That((NewFunction(mut *env.h, sid, &rec, 5, word.BoxInt32(1), NoSlots[..]) else { 0 }) == 0)
    ck.That((NewFunction(mut *env.h, sid, &rec, 5, word.Hole, NoSlots[..]) else { 0 }) == 0 && WalksClean(&*env))
}

test "L1-22 CL1: a function with k captures, k from 0 to 16, has the size its layout gives" (sys: &System) {
    ck := WithEnv(sys, SizesBody)
    Assert(ck.failed == 0 && ck.seen > 100)
}

/// CL3 and CL5: a cell starts in the TDZ, a checked read refuses it, a store initializes it, and two closures sharing
/// the cell see each other's writes; a cell holds any special (an internal place) but no sentinel, and a checked read
/// lets neither TDZ marker out (the hole and the uninitialized special). V7: a cell's capture word passes the walk in
/// a capture position and fails it in a property slot.
CellsBody(env: mut Env, ck: mut Checks) {
    c := NewCell(mut *env.h, TdzSpecial) else {
        ck.That(false)
        return
    }
    ck.That(env.h.ShapeId(c) == CellLayout && LoadCell(&*env.h, c) == word.Hole)
    ck.That(LoadCellChecked(&*env.h, c).IsNone() && IsTdz(LoadCell(&*env.h, c)))
    ck.That(!StoreCell(mut *env.h, c, word.Exc) && !StoreCell(mut *env.h, c, word.Term) && LoadCellChecked(&*env.h, c).IsNone())
    // The uninitialized special (5) is a TDZ marker too; no other special or value is.
    ck.That(StoreCell(mut *env.h, c, word.Uninitialized) && LoadCellChecked(&*env.h, c).IsNone())
    ck.That(!IsTdz(word.ArgumentsMarker) && !IsTdz(word.Undefined) && !IsTdz(word.BoxInt32(5)) && !IsTdz(word.OptimizedOut))
    // A cell is an internal place: the TDZ special stored back (a re-entered scope) is valid there and walks clean.
    ck.That(StoreCell(mut *env.h, c, TdzSpecial) && WalksClean(&*env))
    ck.That((NewCell(mut *env.h, word.Term) else { 0 }) == 0)
    ck.That(StoreCell(mut *env.h, c, word.BoxInt32(7)))
    ck.That((LoadCellChecked(&*env.h, c) else { 0 }) == word.BoxInt32(7))
    w := CellCapture(c)
    ck.That(word.IsObject(w) && CaptureCell(w) == c)
    f1 := Function(mut *env, 1, [w, word.BoxInt32(1)][..], 0)
    f2 := Function(mut *env, 2, [word.True, w][..], 0)
    ck.That(f1 != 0 && f2 != 0)
    // f1 writes through its capture; f2 reads the write through its own (CL3: one cell, shared).
    ck.That(StoreCell(mut *env.h, CaptureCell(LoadCapture(&*env.h, f1, 2, 0)), word.Box(2.5)))
    ck.That(LoadCell(&*env.h, CaptureCell(LoadCapture(&*env.h, f2, 2, 1))) == word.Box(2.5))
    // A reference store into an old cell keeps the walk sound (CL3: the barrier, CT6).
    o := Ordinary(mut *env)
    ck.That(o != 0 && StoreCell(mut *env.h, c, word.EncodeObjectUnchecked(o)) && WalksClean(&*env))
    // V7: the cell's capture word in a property slot is a JavaScript-visible reference to a non-object.
    f3 := Function(mut *env, 3, [word.Null][..], 1)
    slot := cell.InlineSlotOffset(FunctionInternalWords(1), 0)
    ck.That(f3 != 0 && env.h.StoreValue(f3, FunctionCellSize(1, 1), slot, w))
    hooks := cx.NoVerifyHooks
    r := WalkWith(&*env, &hooks) else {
        ck.That(false)
        return
    }
    ck.That(r.fault == walk.Fault.NonObjectRef && r.at == f3)
    ck.That(env.h.StoreValue(f3, FunctionCellSize(1, 1), slot, word.Undefined) && WalksClean(&*env))
}

test "L1-22 CL3, CL5: cells, the TDZ special, and a cell shared by two closures" (sys: &System) {
    ck := WithEnv(sys, CellsBody)
    Assert(ck.failed == 0 && ck.seen > 10)
}

/// CL7: a function with more than 64 captures holds them in a capture block named by its one capture word; a 65-word
/// inline capture list is refused; the block may hold cells' capture words (V7's capture positions) and walks clean.
BlockBody(env: mut Env, ck: mut Checks) {
    c := NewCell(mut *env.h, word.BoxInt32(-1)) else {
        ck.That(false)
        return
    }
    var words: [70]word.Value = [0; 70]
    for j in 0..70 {
        words[j] = if j == 69 { CellCapture(c) } else { word.BoxInt32(Trunc[i32](Cast[i64](j))) }
    }
    ck.That(Function(mut *env, 9, words[0..65], 0) == 0)
    blk := NewCaptureList(mut *env.h, words[..]) else {
        ck.That(false)
        return
    }
    ck.That(env.h.ShapeId(blk) == CaptureListLayout && CaptureListLen(&*env.h, blk) == 70)
    f := Function(mut *env, 9, [word.EncodeObjectUnchecked(blk)][..], 0)
    ck.That(f != 0)
    named := word.RefIndex(LoadCapture(&*env.h, f, 1, 0))
    ck.That(LoadCaptureListAt(&*env.h, named, 70, 0) == word.BoxInt32(0) && LoadCaptureListAt(&*env.h, named, 70, 68) == word.BoxInt32(68))
    ck.That(LoadCell(&*env.h, CaptureCell(LoadCaptureListAt(&*env.h, named, 70, 69))) == word.BoxInt32(-1))
    desc := env.types.Get(InstanceInternalCaptureList)
    ck.That(CaptureListBytes(70) == desc.CellSize(0) +% (desc.VarBytes(70) else { 0 }))
    ck.That(WalksClean(&*env))
}

test "L1-22 CL7: the capture block of a function with more than 64 captures" (sys: &System) {
    ck := WithEnv(sys, BlockBody)
    Assert(ck.failed == 0 && ck.seen > 5)
}

/// CL6: a module's binding cells live in its environment's cell list; an importing function captures the exporter's
/// cell, so the import is live: it sees the TDZ, then the initialization, then a later write.
ModuleBody(env: mut Env, ck: mut Checks) {
    lex := NewCell(mut *env.h, TdzSpecial) else {
        ck.That(false)
        return
    }
    v := NewCell(mut *env.h, word.Undefined) else {
        ck.That(false)
        return
    }
    bindings := NewCaptureList(mut *env.h, [CellCapture(lex), CellCapture(v)][..]) else {
        ck.That(false)
        return
    }
    importer := Function(mut *env, 4, [LoadCaptureListAt(&*env.h, bindings, 2, 0)][..], 0)
    ck.That(importer != 0)
    imported := CaptureCell(LoadCapture(&*env.h, importer, 1, 0))
    ck.That(LoadCellChecked(&*env.h, imported).IsNone())
    ck.That(StoreCell(mut *env.h, lex, word.BoxInt32(1)))
    ck.That((LoadCellChecked(&*env.h, imported) else { 0 }) == word.BoxInt32(1))
    ck.That(StoreCell(mut *env.h, CaptureCell(LoadCaptureListAt(&*env.h, bindings, 2, 0)), word.BoxInt32(2)))
    ck.That((LoadCellChecked(&*env.h, imported) else { 0 }) == word.BoxInt32(2))
    ck.That((LoadCellChecked(&*env.h, v) else { 0 }) == word.Undefined)
    ck.That(WalksClean(&*env))
}

test "L1-23 CL6: module bindings are cells, and an import is a live binding" (sys: &System) {
    ck := WithEnv(sys, ModuleBody)
    Assert(ck.failed == 0 && ck.seen > 5)
}

/// CL4: a chain `evalvars` -> `with` -> `static`; the accessors and the outer walk; a static entry's cell by its
/// descriptor position; the eval table installed once; refused records. HV1-lite's `DynEnv` check through the walk
/// and a real `VerifyContext` passes the sound chain and fails a planted wrong kind, a `static` kind over a `with`
/// object, an `object` of `undefined` on a `with` or `static` entry, and a corrupted `outer`; a dangling `outer` or
/// `object` fails the check itself, which never reads through it (HV4).
DynEnvBody(env: mut Env, ck: mut Checks) {
    x := NewCell(mut *env.h, TdzSpecial) else {
        ck.That(false)
        return
    }
    y := NewCell(mut *env.h, word.BoxInt32(5)) else {
        ck.That(false)
        return
    }
    cells := NewCaptureList(mut *env.h, [CellCapture(x), CellCapture(y)][..]) else {
        ck.That(false)
        return
    }
    o := Ordinary(mut *env)
    tbl := Ordinary(mut *env)
    st := NewStaticEnv(mut *env.h, 7, cells, word.Undefined) else { 0 }
    wi := NewWithEnv(mut *env.h, word.EncodeObjectUnchecked(o), word.EncodeObjectUnchecked(st)) else { 0 }
    ev := NewEvalVarsEnv(mut *env.h, word.EncodeObjectUnchecked(wi)) else { 0 }
    ck.That(o != 0 && tbl != 0 && st != 0 && wi != 0 && ev != 0)
    // Refused: a `with` over a non-object, an outer that is no `DynEnv`, a static scope over a non-list.
    ck.That((NewWithEnv(mut *env.h, word.BoxInt32(1), word.Undefined) else { 0 }) == 0)
    ck.That((NewEvalVarsEnv(mut *env.h, word.EncodeObjectUnchecked(o)) else { 0 }) == 0)
    ck.That((NewStaticEnv(mut *env.h, 1, o, word.Undefined) else { 0 }) == 0)
    // The walk from the innermost entry: evalvars, with, static, end.
    var kinds: [3]u32 = [9, 9, 9]
    var at := ev
    var n: int = 0
    for n < 3 {
        if k := EnvKind(&*env.h, at) {
            kinds[n] = KindWord(k)
        }
        n += 1
        at = EnvOuter(&*env.h, at) else {
            break
        }
    }
    ck.That(n == 3 && kinds[0] == 1 && kinds[1] == 0 && kinds[2] == 2)
    ck.That(EnvObject(&*env.h, wi) == word.EncodeObjectUnchecked(o) && EnvDescriptor(&*env.h, st) == 7 && EnvDescriptor(&*env.h, wi) == 0)
    // A static scope's name resolves to its cell, TDZ included.
    ck.That(StaticCell(&*env.h, st, 2, 0) == x && LoadCellChecked(&*env.h, StaticCell(&*env.h, st, 2, 0)).IsNone())
    ck.That((LoadCellChecked(&*env.h, StaticCell(&*env.h, st, 2, 1)) else { 0 }) == word.BoxInt32(5))
    // The eval variable table: once, and only on an `evalvars` entry.
    ck.That(EnvObject(&*env.h, ev) == word.Undefined && !SetEvalTable(mut *env.h, wi, word.EncodeObjectUnchecked(tbl)))
    ck.That(SetEvalTable(mut *env.h, ev, word.EncodeObjectUnchecked(tbl)) && !SetEvalTable(mut *env.h, ev, word.EncodeObjectUnchecked(o)))
    ck.That(EnvObject(&*env.h, ev) == word.EncodeObjectUnchecked(tbl))
    // HV1-lite's check, behind VerifyHooks with a real context.
    vctx := trusted.VerifyContext.New((&*env.h).Cage(), (&*env.h).Blocks(), env.ss.Table())
    hooks := cx.VerifyHooks(ctx: vctx.Ctx(), shape_checksum: none, check_object: some(CheckDynEnvHook), check_shape: none)
    clean := WalkWith(&*env, &hooks) else {
        ck.That(false)
        return
    }
    ck.That(clean.Ok())
    ck.That(PlantFails(env, &hooks, wi, OffDynEnvKind, 3, 0))
    ck.That(PlantFails(env, &hooks, wi, OffDynEnvKind, 2, 0))
    ck.That(PlantFails(env, &hooks, wi, OffDynEnvDescriptor, 9, 0))
    ck.That(PlantFails(env, &hooks, st, OffDynEnvKind, 0, 2))
    wi_obj := word.EncodeObjectUnchecked(o)
    st_obj := word.EncodeObjectUnchecked(cells)
    ck.That(PlantValueFails(env, &hooks, ev, OffDynEnvOuter, wi_obj, word.EncodeObjectUnchecked(wi)))
    ck.That(PlantValueFails(env, &hooks, wi, OffDynEnvObject, word.Undefined, wi_obj))
    ck.That(PlantValueFails(env, &hooks, st, OffDynEnvObject, word.Undefined, st_obj))
    // A dangling `outer` or `object` (the second granule of `o`, no cell start): the walk reports the dangling word
    // first, and the check fails on its own without reading through it (HV4's assertion would end the test).
    dangling := word.EncodeObjectUnchecked(o +% 1)
    ck.That(DanglingFails(env, ev, OffDynEnvOuter, dangling, word.EncodeObjectUnchecked(wi)))
    ck.That(DanglingFails(env, wi, OffDynEnvObject, dangling, wi_obj))
    ck.That(DanglingFails(env, st, OffDynEnvObject, dangling, st_obj))
    ck.That(CheckDynEnv((&*env.h).Cage(), (&*env.h).Blocks(), o) == cx.CheckPassed)
}

/// True when the walk with `hooks` reports one fault: the `DynEnv` check failing at `e`.
FailsOnlyAt(env: &Env, hooks: &cx.VerifyHooks, e: u32): bool {
    r := WalkWith(env, hooks) else {
        return false
    }
    return r.fault == walk.Fault.ObjectCheck && r.at == e && r.detail == DynEnvCheckFailed && r.failures == 1
}

/// True when the walk with `hooks` finds nothing.
CleanWith(env: &Env, hooks: &cx.VerifyHooks): bool {
    r := WalkWith(env, hooks) else {
        return false
    }
    return r.Ok()
}

/// Plants raw 32-bit `bad` at `off` of `DynEnv` `e`, asserts the walk reports the `DynEnv` check failing at `e`, and
/// restores `good`.
PlantFails(env: mut Env, hooks: &cx.VerifyHooks, e: u32, off: u64, bad: u32, good: u32): bool {
    if !env.h.StoreRaw32(e, DynEnvBytes, off, bad) {
        return false
    }
    failed := FailsOnlyAt(&*env, hooks, e)
    return env.h.StoreRaw32(e, DynEnvBytes, off, good) && failed && CleanWith(&*env, hooks)
}

/// `PlantFails` for a value word.
PlantValueFails(env: mut Env, hooks: &cx.VerifyHooks, e: u32, off: u64, bad: word.Value, good: word.Value): bool {
    if !env.h.StoreValue(e, DynEnvBytes, off, bad) {
        return false
    }
    failed := FailsOnlyAt(&*env, hooks, e)
    return env.h.StoreValue(e, DynEnvBytes, off, good) && failed && CleanWith(&*env, hooks)
}

/// Plants dangling reference `bad` at `off` of `DynEnv` `e`: the walk reports it as `DanglingRef` (V7) and the
/// `DynEnv` check, called directly, fails; then restores `good`.
DanglingFails(env: mut Env, e: u32, off: u64, bad: word.Value, good: word.Value): bool {
    if !env.h.StoreValue(e, DynEnvBytes, off, bad) {
        return false
    }
    hooks := cx.NoVerifyHooks
    r := WalkWith(&*env, &hooks) else {
        return false
    }
    failed := r.fault == walk.Fault.DanglingRef && r.at == e && CheckDynEnv((&*env.h).Cage(), (&*env.h).Blocks(), e) == DynEnvCheckFailed
    return env.h.StoreValue(e, DynEnvBytes, off, good) && failed && WalksClean(&*env)
}

test "L1-23 CL4: DynEnv records, the chain walk, and HV1-lite's DynEnv kind check" (sys: &System) {
    ck := WithEnv(sys, DynEnvBody)
    Assert(ck.failed == 0 && ck.seen > 15)
}

/// A function reaches its function state record through its function index; an index with no live
/// record reaches none (SX8).
FnStateBody(env: mut Env, ck: mut Checks) {
    var ct := trusted.CodeTable.New(4096, 16) else {
        ck.That(false)
        return
    }
    defer ct.Release()
    idx := ct.AllocRayFunction(1, 4) else {
        ck.That(false)
        return
    }
    f := Function(mut *env, idx, [word.Null][..], 0)
    ck.That(f != 0 && FunctionIndex(&*env.h, f) == idx)
    st := FunctionState(&*env.h, ct.States(), f) else {
        ck.That(false)
        return
    }
    ck.That(!st.HasImage() && !st.IsVerified())
    g := Function(mut *env, idx +% 7, [word.Null][..], 0)
    ck.That(g != 0 && FunctionState(&*env.h, ct.States(), g).IsNone())
}

test "L1-22 CL8: a function's state record through its function index" (sys: &System) {
    ck := WithEnv(sys, FnStateBody)
    Assert(ck.failed == 0 && ck.seen == 3)
}

test "L1-22: the capture list registers once, sized by its count in untraced bytes" {
    var types := trusted.InstanceTypeTable.NewDefault().Must()
    defer types.Release()
    cell.PopulateInstanceTypeTable(mut types).Must()
    RegisterClosureTypes(mut types).Must()
    d := types.Get(InstanceInternalCaptureList)
    Assert(d.IsValid() && d.var_kind == trusted.VarCaptures && d.CellSize(0) == OffCaptureListWords)
    Assert(DynEnvBytes == types.Get(cell.InstanceInternalDynEnv).CellSize(0) && CellBytes == types.Get(cell.InstanceInternalCell).CellSize(0))
    Assert(elements.LayoutAnyStore != CaptureListLayout && cage.CellHeaderBytes == OffCellValue)
}
