// Why: HTML WindowProxy objects must keep stable object identity across navigation by swapping their underlying [[Window]] target in place.
// What: InstanceWindowProxy, WindowProxyInternalWords, OffWindowProxyTarget, WindowProxyCellSize, WindowProxyShapeKey, WindowProxyAlloc, WindowProxyTarget, WindowProxyTargetChecked, and WindowProxySwapTarget.
// How: allocates a 24-byte ExoticGet cell with one traced internal Value field at byte 16 and updates it via ObjectHeap.StoreValue so GC barriers and held references remain valid.

import cell
import closure
import elements
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import shape

// WindowProxy exotic objects.
//
// Layout:
// - `InstanceWindowProxy` (47) carries `InstFlagExoticGet` / `ShapeFlagExoticGet` (PR4), zero own property slots,
//   and 1 traced `word.Value` internal field (`OffWindowProxyTarget` at byte 16) holding the current `Window` target.
// - Navigation swaps the target in place via `WindowProxySwapTarget` (`h.StoreValue` with Halo write barrier), so
//   existing held references to the `WindowProxy` immediately see the new `Window` without shape invalidation (EX9, BW3).

/// Re-exported instance type: `WindowProxy` (47).
export const InstanceWindowProxy: u16 = cell.InstanceWindowProxy

/// Number of fixed internal words carried by every `WindowProxy` cell (EX9).
export const WindowProxyInternalWords: u32 = 1

/// Byte offset of `WindowProxy`'s internal `[[Window]]` target field (`cage.ObjectHeaderBytes`, 16).
export const OffWindowProxyTarget: u64 = cage.ObjectHeaderBytes

/// Fixed byte size of every `WindowProxy` cell (16-byte header + 1 internal `Value` word = 24 bytes).
export const WindowProxyCellSize: u64 = cell.ObjectCellSize(WindowProxyInternalWords, 0)

/// Constructs the root shape key for a `WindowProxy` in `realm_subspace` with prototype `proto` (`S9`, `PR4`, `EX9`).
/// Sets zero inline property slots and 1 internal word; `ShapeFlagExoticGet` is populated from `InstanceWindowProxy`.
export WindowProxyShapeKey(proto: u64, realm_subspace: u16, owner: u32): shape.RootShapeKey {
    return shape.MakeRootShapeKey(InstanceWindowProxy, proto, 0, Trunc[u8](WindowProxyInternalWords), realm_subspace, owner)
}

IsValidWindowProxyShape(rec: &trusted.ShapeRecord): bool {
    return rec.IsValid() &&
        rec.instance_type == InstanceWindowProxy &&
        u32(rec.internal_words) == WindowProxyInternalWords &&
        rec.inline_cap == 0 &&
        (rec.flags & shape.ShapeFlagExoticGet) != 0 &&
        (rec.flags & shape.ShapeFlagDictionary) == 0
}

/// Allocates an EX9 `WindowProxy` cell of shape `shape_id` (record `rec`) with `[[Window]]` initialized to `word.Null`.
/// Callers must root any target `Window` in `Temps` across this allocation (`CS38`) and install it via
/// `WindowProxySwapTarget` before exposing the `WindowProxy` to JavaScript (`EX9`).
/// Fails with `vm.RangeError` if `rec` is not a valid `InstanceWindowProxy` shape.
export WindowProxyAlloc(
    h: mut elements.ObjectHeap,
    shape_id: u32,
    rec: &trusted.ShapeRecord,
): vm.Error!u32 {
    if !IsValidWindowProxyShape(rec) {
        fail vm.RangeError
    }
    o := try closure.NewObjectCell(h, shape_id, rec, elements.KindNone, closure.NoSlots[..])
    if o.size != WindowProxyCellSize || !h.InitValue(o.idx, o.size, OffWindowProxyTarget, word.Null) {
        fail vm.RangeError
    }
    return o.idx
}

/// Reads the current `[[Window]]` target value stored in `WindowProxy` cell `proxy` (`EX9`, `BW3`).
export WindowProxyTarget(h: &elements.ObjectHeap, proxy: u32): word.Value {
    return h.LoadValue(proxy, WindowProxyCellSize, OffWindowProxyTarget)
}

/// Verified read of `WindowProxy` cell `proxy`'s current `[[Window]]` target (`none` if `proxy` is invalid or not
/// an `InstanceWindowProxy` cell, `G1`).
export WindowProxyTargetChecked(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, proxy: u32): ?word.Value {
    if proxy == 0 || h.Blocks().CheckCellAccess(proxy, cage.OffShapeId, 4, cage.ObjectHeaderBytes) != cage.Hv4Status.Ok {
        return none
    }
    rec := ss.GetShape(h.ShapeId(proxy))
    if !IsValidWindowProxyShape(&rec) {
        return none
    }
    if h.Blocks().CheckCellAccess(proxy, OffWindowProxyTarget, 8, WindowProxyCellSize) != cage.Hv4Status.Ok {
        return none
    }
    v := h.LoadValue(proxy, WindowProxyCellSize, OffWindowProxyTarget)
    if !word.IsObject(v) || word.RefIndex(v) == 0 {
        return none
    }
    return some(v)
}

/// Replaces `WindowProxy` cell `proxy`'s `[[Window]]` target with `new_target` (EX9 navigation swap, `BW3`).
/// Uses `ObjectHeap.StoreValue` so Halo's generational/concurrent write barrier records any new cross-generation edge.
/// Fails with `vm.RangeError` if `proxy` is not a `WindowProxy` or `new_target` is not a non-`WindowProxy` Object.
export WindowProxySwapTarget(
    h: mut elements.ObjectHeap,
    ss: &shape.ShapeSpace,
    proxy: u32,
    new_target: word.Value,
): vm.Error!void {
    if proxy == 0 || !word.IsObject(new_target) {
        fail vm.RangeError
    }
    if h.Blocks().CheckCellAccess(proxy, cage.OffShapeId, 4, cage.ObjectHeaderBytes) != cage.Hv4Status.Ok {
        fail vm.RangeError
    }
    rec := ss.GetShape(h.ShapeId(proxy))
    if !IsValidWindowProxyShape(&rec) {
        fail vm.RangeError
    }
    if h.Blocks().CheckCellAccess(proxy, OffWindowProxyTarget, 8, WindowProxyCellSize) != cage.Hv4Status.Ok {
        fail vm.RangeError
    }
    target_idx := word.RefIndex(new_target)
    if target_idx == 0 || h.Blocks().CheckCellAccess(target_idx, cage.OffShapeId, 4, cage.ObjectHeaderBytes) != cage.Hv4Status.Ok {
        fail vm.RangeError
    }
    target_rec := ss.GetShape(h.ShapeId(target_idx))
    if !target_rec.IsValid() || target_rec.instance_type == InstanceWindowProxy {
        fail vm.RangeError
    }
    if !h.StoreValue(proxy, WindowProxyCellSize, OffWindowProxyTarget, new_target) {
        fail vm.RangeError
    }
}
