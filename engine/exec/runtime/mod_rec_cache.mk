// Native per-agent module-record and internal-registry pin caches.
//
// Every `Op.LdModuleVar` / `Op.StModuleVar` / `Op.ImportMeta` used to resolve the running function's ES module record
// by formatting a `"__mod_<fn_index>"` key, interning it as an atom, scanning every pinned root for the internal
// registry holder and doing a generic named-property lookup on the registry dictionary: hundreds of nanoseconds per
// module-scope binding read in hot loops (Velox probe: `~330 ns` vs `~1 ns` for the identical script).
// The registry stays the source of truth; these caches mirror it on the agent's `JobQueue`, are written through at the
// only `__mod_` writers (module link, snapshot restore) and are revalidated on every hit, so a miss or a stale entry
// costs exactly the previous slow path and never changes the observable result.

import oct_heap.cage
import oct_heap.word
import oct_object.closure

/// `JobQueue.mod_rec_last_fn` naming no function (no function has this index).
const NoModRecFn: u32 = 0xFFFF_FFFF

/// The cached generation-tagged `mod_rec` pin handle `(gen << 32) | idx` of compiled function `fn_index`.
export JobQueue.CachedModRecPin(&self, fn_index: u32): ?u64 {
    if fn_index == self.mod_rec_last_fn && fn_index != NoModRecFn {
        return some(self.mod_rec_last_handle)
    }
    v := self.mod_rec_pins.Get(&fn_index) else { return none }
    return some(*v)
}

/// `CachedModRecPin` for a reader that may remember its answer as the last entry: the same handle.
JobQueue.CachedModRecPinNoting(mut self, fn_index: u32): ?u64 {
    if fn_index == self.mod_rec_last_fn && fn_index != NoModRecFn {
        return some(self.mod_rec_last_handle)
    }
    v := self.mod_rec_pins.Get(&fn_index) else { return none }
    handle := *v
    self.mod_rec_last_fn = fn_index
    self.mod_rec_last_handle = handle
    return some(handle)
}

/// Records `fn_index -> mr_pin` (tagged with the slot's current generation) in the native module-record cache
///. A failed insert only costs the slow registry path on the next access, so allocation failure is not
/// an error here.
export JobQueue.CacheModRecPin(mut self, fn_index: u32, mr_pin: u32) {
    at := Cast[int](mr_pin)
    if at >= self.pinned_gens.Len() {
        return
    }
    handle := (u64(self.pinned_gens.Items()[at]) << 32) | u64(mr_pin)
    // The last entry follows the map: it names this key with this handle only if the map now holds it.
    self.mod_rec_last_fn = NoModRecFn
    self.mod_rec_pins.Set(fn_index, handle) else { return }
    self.mod_rec_last_fn = fn_index
    self.mod_rec_last_handle = handle
}

/// Number of `fn_index -> mod_rec` entries in the native module-record cache.
export JobQueue.CachedModRecCount(&self): int {
    return self.mod_rec_pins.Len()
}

/// The cached pinned-root index of the internal registry holder cell, if recorded.
export JobQueue.CachedInternalRegPin(&self): ?u32 {
    return self.internal_reg_pin
}

/// Records the pinned-root index of the internal registry holder cell.
export JobQueue.CacheInternalRegPin(mut self, pin: u32) {
    self.internal_reg_pin = some(pin)
}

/// Looks up the module state `CaptureList` (`mod_rec`) of compiled function `fn_idx`:
/// the native `JobQueue` pin cache first, else the `InternalRegistry` `__mod_<fn_idx>` entry (stored as a boxed
/// `JobQueue` pin index so no `InstanceCaptureList` sits in `Place.Slot`, HV1), whose pin is then cached.
export FindModuleRecForFn(env: mut Env, fn_idx: u32): ?word.Value {
    if handle := env.jobs.CachedModRecPinNoting(fn_idx) {
        mr := GetPinnedJobRootGen(&*env, handle)
        if word.IsObject(mr) {
            return some(mr)
        }
    }
    var sc := env.scratch.Sub() else {
        return none
    }
    defer sc.Free()
    key := RealmCacheKey(&sc, "__mod_", fn_idx) else {
        return none
    }
    v := InternalRegGetBytes(env, key)
    if word.IsInt32(v) {
        raw := word.UnboxInt32(v)
        if raw >= 0 {
            pin := Trunc[u32](raw)
            mr := GetPinnedJobRoot(&*env, pin)
            if word.IsObject(mr) {
                env.jobs.CacheModRecPin(fn_idx, pin)
                return some(mr)
            }
        }
    }
    if word.IsObject(v) {
        return some(v)
    }
    return none
}

/// Reads live module variable `slot` of compiled function `fn_idx` without leaving the JIT's generic-op leaf
///: `some(value)` only when the cached module record, its cells list, the slot's cell and an initialized
/// (non-TDZ) value are all present, else `none` so the caller takes the generic `LdModuleVarAt` path, which also owns
/// every throw (TDZ `ReferenceError`) and internal-error report.
export TryLoadModuleVarFast(env: mut Env, fn_idx: u32, slot: u32): ?word.Value {
    mod_rec := FindModuleRecForFn(env, fn_idx) else {
        return none
    }
    cells_w := CaptureListAtIn(&*env, word.RefIndex(mod_rec), ModRecLen, ModSlotCells)
    if !word.IsObject(cells_w) {
        return none
    }
    c_idx := word.RefIndex(cells_w)
    c_hdr := env.s.bt.ReadCell(env.s.c, c_idx, closure.OffCaptureListWords) else {
        return none
    }
    n := c_hdr.U32(closure.OffCaptureListCount)
    if slot >= n {
        return none
    }
    c_full := c_hdr.Resize(closure.CaptureListBytes(n)) else {
        return none
    }
    raw_w := c_full.Value(closure.OffCaptureListWords +% (u64(slot) << 3))
    if word.IsObject(raw_w) {
        idx := word.RefIndex(raw_w)
        cr := env.s.bt.ReadCell(env.s.c, idx, closure.CellBytes) else {
            return none
        }
        if cr.U32(cage.OffShapeId) == closure.CellLayout {
            v := cr.Value(closure.OffCellValue)
            return if closure.IsTdz(v) { none } else { some(v) }
        }
    }
    return if closure.IsTdz(raw_w) { none } else { some(raw_w) }
}

/// The value of live module variable `slot` of compiled function `fn_idx` when that binding is an initialized `const`
/// declared by the module itself (not an import) and holds a primitive that is no heap reference (a number, a boolean,
/// `null` or `undefined`): such a binding can never change again, so a compiler may fold its reads into a constant
///. Read-only: only an already-cached module record is consulted, and any miss, TDZ hole, mutable or
/// imported binding, or heap value answers `none`, which keeps the ordinary read.
export ModuleVarConstPrimitive(env: &Env, fn_idx: u32, slot: u32): ?word.Value {
    handle := env.jobs.CachedModRecPin(fn_idx) else { return none }
    mod_rec := GetPinnedJobRootGen(env, handle)
    if !word.IsObject(mod_rec) {
        return none
    }
    mr_idx := word.RefIndex(mod_rec)
    if CaptureListLenIn(env, mr_idx) < ModRecLen {
        return none
    }
    flags_w := CaptureListAtIn(env, mr_idx, ModRecLen, ModSlotFlags)
    cells_w := CaptureListAtIn(env, mr_idx, ModRecLen, ModSlotCells)
    if !word.IsObject(flags_w) || !word.IsObject(cells_w) {
        return none
    }
    f_idx := word.RefIndex(flags_w)
    nf := CaptureListLenIn(env, f_idx)
    c_idx := word.RefIndex(cells_w)
    nc := CaptureListLenIn(env, c_idx)
    if slot >= nf || slot >= nc {
        return none
    }
    fl := CaptureListAtIn(env, f_idx, nf, slot)
    if !word.IsInt32(fl) {
        return none
    }
    bits := word.UnboxInt32(fl)
    if (bits & ModFlagConst) == 0 || (bits & ModFlagImport) != 0 {
        return none
    }
    raw_w := CaptureListAtIn(env, c_idx, nc, slot)
    var v := raw_w
    if word.IsObject(raw_w) {
        idx := word.RefIndex(raw_w)
        if env.s.bt.CellLoadShapeId(env.s.c, idx, closure.CellBytes) != closure.CellLayout {
            return none
        }
        v = env.s.bt.CellLoadValue(env.s.c, idx, closure.CellBytes, closure.OffCellValue)
    }
    if closure.IsTdz(v) {
        return none
    }
    if word.IsInt32(v) || word.IsDouble(v) || word.IsBoolean(v) || word.IsUndefinedOrNull(v) {
        return some(v)
    }
    return none
}

/// Returns the host-assigned module ID (`ModSlotId`, `0` for anonymous/script functions)
/// recorded on the ES module owning compiled function `fn_idx`.
export LookupHostModuleIdForFn(env: mut Env, fn_idx: u32): u32 {
    mod_rec := FindModuleRecForFn(env, fn_idx) else { return 0 }
    mr_idx := word.RefIndex(mod_rec)
    if CaptureListLenIn(&*env, mr_idx) < ModRecLen {
        return 0
    }
    mod_id_w := CaptureListAtIn(&*env, mr_idx, ModRecLen, ModSlotId)
    return Trunc[u32](UnboxU64Num(mod_id_w))
}
