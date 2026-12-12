// Direct `fast_ok` host function registry and `BrandSlot` native-index plumbing on `JobQueue`.
// Lives in `oct_exec.runtime` so Ray ICs (`ray_env_brand.mk`), live Helios profile hydration (`oct_jit.rt`),
// and `octavian` host installation share a single zero-layer-violation contract.

import oct_heap.word

/// Direct zero-`VmStack`-push fast host trampoline:
/// receives `(env, this_val, args)` directly from `HeliosLeafHostFastIn` without pushing a Lumen/native frame.
export type HostFastFn = fn(mut Env, word.Value, []word.Value): word.Value

/// `HostFastMeta.flags` bit 0: matches `helios_ir.CallMayCollect`.
export const HostFastFlagMayCollect: u8 = 1 << 0
/// `HostFastMeta.flags` bit 1: matches `helios_ir.CallMayThrow`.
export const HostFastFlagMayThrow: u8 = 1 << 1
/// `HostFastMeta.flags` bit 2: matches `helios_ir.CallMayRunScript`.
export const HostFastFlagMayRunScript: u8 = 1 << 2

/// 4-bit per-argument guard nibble in `HostFastMeta.arg_guards`: no tag guard required (`JsValue` / `bool`).
export const HostFastArgAny: u8 = 0
/// 4-bit per-argument guard nibble in `HostFastMeta.arg_guards`: requires `CheckTag(Number)` before `CallFast`.
export const HostFastArgNumber: u8 = 1
/// 4-bit per-argument guard nibble in `HostFastMeta.arg_guards`: requires `CheckTag(String)` before `CallFast`.
export const HostFastArgString: u8 = 2

/// Maximum JS argument count carrying per-argument 4-bit guard nibbles inside `arg_guards: u64` (`16 * 4 = 64` bits).
export const HostFastMaxGuardedArgs: u32 = 16
/// Bit width of each per-argument guard nibble inside `HostFastMeta.arg_guards`.
export const HostFastArgGuardBits: u64 = 4
/// Bit mask for one per-argument guard nibble inside `HostFastMeta.arg_guards`.
export const HostFastArgGuardMask: u64 = 0xF

/// Registered `fast_ok` host function entry stored on `JobQueue` for live Helios `CallFast` lowering.
export struct HostFastMeta {
    /// Unique `CodeTable` native `fn_index` identifying this registered cluster host function.
    export fn_index: u32
    /// Declared JS parameter count (excluding `this`).
    export arity: u8
    /// `HostFastFlag*` bitmask matching `helios_ir.CallMay*`.
    export flags: u8
    /// Packed 4-bit per-argument guard nibbles (`HostFastArg*`) for args `0..min(arity, 16) - 1`.
    export arg_guards: u64
    /// Direct zero-`VmStack` fast-call trampoline invoked by `HeliosLeafHostFastIn`.
    export fast_fn: HostFastFn
}

/// Records the `CodeTable` native function indices of `HostBrandSlotGet` and `HostBrandSlotSet`.
export JobQueue.SetBrandSlotNatives(mut self, get_fn: u32, set_fn: u32) {
    self.brand_slot_get_fn = get_fn
    self.brand_slot_set_fn = set_fn
}

/// Returns the registered `CodeTable` native function index of `HostBrandSlotGet` (`0` if unset).
export JobQueue.BrandSlotGetFn(&self): u32 {
    return self.brand_slot_get_fn
}

/// Returns the registered `CodeTable` native function index of `HostBrandSlotSet` (`0` if unset).
export JobQueue.BrandSlotSetFn(&self): u32 {
    return self.brand_slot_set_fn
}

/// Registers a unique-`fn_index` `fast_ok` host function descriptor on `self` for live Helios `CallFast`.
export JobQueue.RegisterHostFast(mut self, meta: HostFastMeta): bool {
    if meta.fn_index == 0 {
        return false
    }
    items := self.host_fast.ItemsMut()
    for i in 0..items.Len() {
        if items[i].fn_index == meta.fn_index {
            items[i] = meta
            return true
        }
    }
    self.host_fast.Push(meta) else { return false }
    return true
}

/// Returns true iff `fn_index` is registered in `self`'s `fast_ok` host function table.
export JobQueue.HasHostFast(&self, fn_index: u32): bool {
    if fn_index == 0 {
        return false
    }
    for m in self.host_fast.Items() {
        if m.fn_index == fn_index {
            return true
        }
    }
    return false
}

/// Looks up a registered `fast_ok` host entry by `fn_index`, returning `(entry_idx, meta)` or `none`.
export JobQueue.LookupHostFast(&self, fn_index: u32): ?(idx: u32, meta: HostFastMeta) {
    if fn_index == 0 {
        return none
    }
    items := self.host_fast.Items()
    for i in 0..items.Len() {
        if items[i].fn_index == fn_index {
            return some((idx: Trunc[u32](i), meta: items[i]))
        }
    }
    return none
}

/// Returns the registered `fast_ok` host entry at table index `idx`, or `none` if out of bounds.
export JobQueue.HostFastAt(&self, idx: u32): ?HostFastMeta {
    items := self.host_fast.Items()
    i := Cast[int](idx)
    if i < 0 || i >= items.Len() {
        return none
    }
    return some(items[i])
}

/// Returns a read-only slice of all registered `fast_ok` host function entries on `self`.
export JobQueue.HostFastEntries(&self): []HostFastMeta from self {
    return self.host_fast.Items()
}
