// Why: with statements, sloppy eval var bindings, and nested dynamic scopes require a linked scope chain in the heap.
// What: DynEnvBytes, DynEnvLayout, offset constants, DynEnvKind, NewWithEnv, NewEvalVarsEnv, NewStaticEnv, EnvKind, EnvDescriptor, EnvOuter, EnvObject, SetEvalTable, StaticCell, DynEnvCheckFailed, CheckDynEnv, CheckDeadDynEnv, and CheckDynEnvHook.
// How: represents each scope link as a 32-byte InstanceInternalDynEnv cell storing kind, descriptor index, outer chain reference, and target object or capture list, paired with a heap-walk invariant checker.

import cell
import elements
import oct_heap.cage
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm

// The `DynEnv` record, an engine-internal layout of 32 bytes matching `cell`'s row for
// `InstanceInternalDynEnv`: word 0 the header; word 1 the kind (low 32: 0 `with`, 1 `evalvars`, 2 `static`) and, for
// `static`, the scope descriptor's constant-pool index (high 32), raw; word 2 `outer`, a `DynEnv` or `undefined`;
// word 3 `object`: the `with` object, the eval variable table (`undefined` until the first `var` an eval adds), or the
// `static` scope's cell list (a capture list of cells' capture words). A `DynEnv` is never a JavaScript value: only
// `dynenv` bindings, capture words and other `DynEnv`s name it; name-resolution walks live in `oct_exec`.

/// Byte size of a `DynEnv` (CL4).
export const DynEnvBytes: u64 = 32

/// Byte offset of the kind (raw, low 32 bits).
export const OffDynEnvKind: u64 = 8

/// Byte offset of the scope descriptor index (raw, high 32 bits of word 1).
export const OffDynEnvDescriptor: u64 = 12

/// Byte offset of `outer`.
export const OffDynEnvOuter: u64 = 16

/// Byte offset of `object`.
export const OffDynEnvObject: u64 = 24

/// The layout id of a `DynEnv`: its internal instance type.
export const DynEnvLayout: u32 = u32(cell.InstanceInternalDynEnv)

/// What a `DynEnv` entry is (CL4).
export enum DynEnvKind {
    /// A `with` statement's object environment.
    With
    /// The variable scope a sloppy direct `eval` may extend.
    EvalVars
    /// A scope whose cells an eval or a `with` body may name.
    Static
}

/// CL4's kind word of a `with` entry.
const KindWordWith: u32 = 0

/// CL4's kind word of an `evalvars` entry.
const KindWordEvalVars: u32 = 1

/// CL4's kind word of a `static` entry; the largest valid kind word.
const KindWordStatic: u32 = 2

/// The raw kind word of `k` (CL4's numbering).
KindWord(k: DynEnvKind): u32 {
    return match k {
        .With { KindWordWith }
        .EvalVars { KindWordEvalVars }
        .Static { KindWordStatic }
    }
}

/// Allocates a `DynEnv` of kind `k` with descriptor index `descriptor` (0 unless `static`), `outer` and `object`.
NewDynEnv(h: mut elements.ObjectHeap, k: DynEnvKind, descriptor: u32, outer: word.Value, object: word.Value): vm.Error!u32 {
    if !IsDynEnvOrUndefined(&*h, outer) {
        fail vm.RangeError
    }
    outer_r := elements.PushWordRoot(h.root_scope, outer)
    defer outer_r.Pop()
    obj_r := elements.PushWordRoot(h.root_scope, object)
    defer obj_r.Pop()
    idx := try h.Alloc(DynEnvBytes, DynEnvLayout, 0)
    // The layout has no word 1 (`InstFlagNoWord1`): word 1 is the raw kind | descriptor word, written whole.
    if !h.StoreRaw64(idx, DynEnvBytes, OffDynEnvKind, u64(KindWord(k)) | (u64(descriptor) << 32)) {
        fail vm.RangeError
    }
    if !h.InitValue(idx, DynEnvBytes, OffDynEnvOuter, outer_r.Get()) || !h.InitValue(idx, DynEnvBytes, OffDynEnvObject, obj_r.Get()) {
        fail vm.RangeError
    }
    return idx
}

/// True when `w` is `undefined` or names a `DynEnv`: what `outer` may hold.
IsDynEnvOrUndefined(h: &elements.ObjectHeap, w: word.Value): bool {
    return w == word.Undefined || (word.IsObject(w) && h.ShapeId(word.RefIndex(w)) == DynEnvLayout)
}

/// `PushWith`'s record: a `with` entry over object `object` (after ToObject) inside `outer`.
export NewWithEnv(h: mut elements.ObjectHeap, object: word.Value, outer: word.Value): vm.Error!u32 {
    if !word.IsObject(object) {
        fail vm.RangeError
    }
    return try NewDynEnv(h, DynEnvKind.With, 0, outer, object)
}

/// `PushEvalScope`'s record: an `evalvars` entry inside `outer`, its table `undefined` until an eval adds a `var`.
export NewEvalVarsEnv(h: mut elements.ObjectHeap, outer: word.Value): vm.Error!u32 {
    return try NewDynEnv(h, DynEnvKind.EvalVars, 0, outer, word.Undefined)
}

/// `PushStaticScope`'s record: a `static` entry for the scope whose descriptor is constant `descriptor` and whose cells
/// are capture list `cells`, inside `outer`.
export NewStaticEnv(h: mut elements.ObjectHeap, descriptor: u32, cells: u32, outer: word.Value): vm.Error!u32 {
    if h.ShapeId(cells) != CaptureListLayout {
        fail vm.RangeError
    }
    return try NewDynEnv(h, DynEnvKind.Static, descriptor, outer, word.EncodeObjectUnchecked(cells))
}

/// Returns `env`'s kind, or none for a corrupted kind word.
export EnvKind(h: &elements.ObjectHeap, env: u32): ?DynEnvKind {
    k := h.LoadU32(env, DynEnvBytes, OffDynEnvKind)
    return if k == KindWordWith { some(DynEnvKind.With) } else if k == KindWordEvalVars { some(DynEnvKind.EvalVars) } else if k == KindWordStatic { some(DynEnvKind.Static) } else { none }
}

/// Returns a `static` entry's scope descriptor index.
export EnvDescriptor(h: &elements.ObjectHeap, env: u32): u32 {
    return h.LoadU32(env, DynEnvBytes, OffDynEnvDescriptor)
}

/// Returns `env`'s outer entry, or none at the chain's end.
export EnvOuter(h: &elements.ObjectHeap, env: u32): ?u32 {
    w := h.LoadValue(env, DynEnvBytes, OffDynEnvOuter)
    return if word.IsObject(w) { some(word.RefIndex(w)) } else { none }
}

/// Returns `env`'s `object` field: the `with` object, the eval variable table or `undefined`, or the cell list.
export EnvObject(h: &elements.ObjectHeap, env: u32): word.Value {
    return h.LoadValue(env, DynEnvBytes, OffDynEnvObject)
}

/// Installs the eval variable table `table` of `evalvars` entry `env`, made by the first `var` a sloppy direct eval
/// adds; false for another kind or a table already installed.
export SetEvalTable(h: mut elements.ObjectHeap, env: u32, table: word.Value): bool {
    if !word.IsObject(table) || h.LoadU32(env, DynEnvBytes, OffDynEnvKind) != KindWordEvalVars || EnvObject(&*h, env) != word.Undefined {
        return false
    }
    return h.StoreValue(env, DynEnvBytes, OffDynEnvObject, table)
}

/// Returns the cell at position `i` of `static` entry `env`'s cell list of `n` cells, the position and count its scope
/// descriptor gives; the caller reads it with `LoadCellChecked` (the TDZ check).
export StaticCell(h: &elements.ObjectHeap, env: u32, n: u32, i: u32): u32 {
    cells := word.RefIndex(EnvObject(h, env))
    return CaptureCell(LoadCaptureListAt(h, cells, n, i))
}

/// The error code returned by `CheckDynEnv` for an invalid DynEnv invariant ('C', 'L', 4).
export const DynEnvCheckFailed: u32 = (u32(0x43) << 16) | cx.InvariantCode(0x4C, 4)

/// Heap-verification check for `DynEnv` cells: `cx.CheckPassed` for a cell that is not a `DynEnv` or is a sound
/// one, else `DynEnvCheckFailed`. Sound: its kind is one of the three; a descriptor index only on `static`; `outer` is
/// `undefined` or a `DynEnv`; `object` agrees with the kind (a `with` entry's is an object, an `evalvars` entry's
/// `undefined` or an object, a `static` entry's a capture list).
export CheckDynEnv(c: &cage.Cage, bt: &trusted.BlockTable, idx: u32): u32 {
    return CheckDynEnvMode(c, bt, idx, true)
}

/// Checks the kind and local field encodings of an unswept dead DynEnv without reading its former referents.
export CheckDeadDynEnv(c: &cage.Cage, bt: &trusted.BlockTable, idx: u32): u32 {
    return CheckDynEnvMode(c, bt, idx, false)
}

CheckDynEnvMode(c: &cage.Cage, bt: &trusted.BlockTable, idx: u32, follow: bool): u32 {
    if bt.CellLoadShapeId(c, idx, cage.CellHeaderBytes) != DynEnvLayout {
        return cx.CheckPassed
    }
    kind := bt.CellLoadRef32(c, idx, DynEnvBytes, OffDynEnvKind)
    desc := bt.CellLoadRef32(c, idx, DynEnvBytes, OffDynEnvDescriptor)
    outer := bt.CellLoadValue(c, idx, DynEnvBytes, OffDynEnvOuter)
    obj := bt.CellLoadValue(c, idx, DynEnvBytes, OffDynEnvObject)
    if kind > KindWordStatic || (kind != KindWordStatic && desc != 0) {
        return DynEnvCheckFailed
    }
    if outer != word.Undefined && (!word.IsObject(outer) || (follow && LayoutAt(c, bt, outer) != DynEnvLayout)) {
        return DynEnvCheckFailed
    }
    if !word.IsObject(obj) {
        return if kind == KindWordEvalVars && obj == word.Undefined { cx.CheckPassed } else { DynEnvCheckFailed }
    }
    if !follow {
        return cx.CheckPassed
    }
    target := LayoutAt(c, bt, obj)
    ok := if kind == KindWordStatic { target == CaptureListLayout } else { target >= trusted.FirstDynamicShapeId }
    return if ok { cx.CheckPassed } else { DynEnvCheckFailed }
}

/// The layout id of the cell an Object-tagged word names, or 0 when it names no cell start in a live block (HV4), so a
/// corrupted field fails the check rather than the access.
LayoutAt(c: &cage.Cage, bt: &trusted.BlockTable, w: word.Value): u32 {
    idx := word.RefIndex(w)
    if bt.CheckCellAccess(idx, 0, 4, cage.CellHeaderBytes) != cage.Hv4Status.Ok {
        return 0
    }
    return bt.CellLoadShapeId(c, idx, cage.CellHeaderBytes)
}

/// `CheckDynEnv` as a `VerifyHooks.check_object` entry: the context word names the cage and block table.
export CheckDynEnvHook(ctx: uint, idx: u32): u32 {
    return trusted.VerifyCheckCell(ctx, idx, CheckDynEnv)
}
