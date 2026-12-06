// Why: Holds process-wide atomic registration state, active-writer refcounts, and telemetry counters for the JIT ETW provider.
// What: `EtwStatus*` constants, `EtwProviderState`, `EtwActiveWriters`, `EtwTryBeginRegister`, `EtwFinishRegister`, `EtwAbortRegister`, `EtwBeginWrite`, `EtwEndWrite`, `EtwTryBeginUnregister`, `EtwFinishUnregister`, `EtwHandle`, `EtwIsEnabled`, `EtwSetEnabled`, `EtwRecordWrite`, `EtwWriteCount`, `EtwLoadCount`, and `EtwUnloadCount`.
// How: Packs the 2-bit registration state and 62-bit active-writer count into one `atomic.Atomic[u64]` word so `EtwTryBeginUnregister` drains concurrent `EventWrite` callers before closing `EtwRegHandle`, with zero `unsafe`.

import std.atomic

// Process-wide ETW provider registration state and counters.
// Held in oct_platform.vm to keep module-level atomics isolated to platform/CAPI state.
// All operations use atomic loads/stores with zero unsafe.

/// ETW provider is unregistered.
export const EtwStatusUnregistered: u32 = 0

/// ETW provider registration is currently in flight on one caller.
export const EtwStatusRegistering: u32 = 1

/// ETW provider is registered with the OS (handle stored in EtwRegHandle).
export const EtwStatusRegistered: u32 = 2

/// ETW provider unregistration is currently in flight on one caller.
export const EtwStatusUnregistering: u32 = 3

const EtwStateMask: u64 = 3
const EtwWriterUnit: u64 = 4
const EtwMaxWriters: u64 = 0x3FFF_FFFF_FFFF_FFFE

// Low 2 bits store EtwStatus*; upper 62 bits count active in-flight EventWrite calls so
// EtwTryBeginUnregister drains every concurrent writer before swapping out and closing EtwRegHandle.
var EtwRegState: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var EtwRegHandle: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var EtwEnabledFlag: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var EtwWriteTotal: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var EtwLoadTotal: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var EtwUnloadTotal: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)

/// Returns the current ETW provider registration state (`EtwStatus*`).
export EtwProviderState(): u32 {
    // acquire; pairs with release stores and CAS updates on EtwRegState
    return Trunc[u32](EtwRegState.Load(atomic.Acquire) & EtwStateMask)
}

/// Returns the current count of active in-flight ETW writer guards.
export EtwActiveWriters(): u64 {
    // acquire; pairs with acq_rel increment in EtwBeginWrite and release decrement in EtwEndWrite
    return EtwRegState.Load(atomic.Acquire) >> 2
}

/// Attempts to claim the transition from `EtwStatusUnregistered` to `EtwStatusRegistering`.
export EtwTryBeginRegister(): bool {
    // acq_rel on success, acquire on failure; pairs with release updates on EtwRegState
    res := EtwRegState.CompareExchange(u64(EtwStatusUnregistered), u64(EtwStatusRegistering), atomic.AcqRel, atomic.Acquire)
    return res.ok
}

/// Publishes `handle` and transitions registration state to `EtwStatusRegistered`.
export EtwFinishRegister(handle: u64) {
    // release; pairs with acquire load in EtwHandle
    EtwRegHandle.Store(handle, atomic.Release)
    // release; pairs with acquire loads in EtwProviderState and EtwBeginWrite
    EtwRegState.Store(u64(EtwStatusRegistered), atomic.Release)
}

/// Clears enabled flag and handle, resetting registration state from `EtwStatusRegistering` to `EtwStatusUnregistered`.
export EtwAbortRegister() {
    // release; pairs with acquire load in EtwIsEnabled
    EtwEnabledFlag.Store(0, atomic.Release)
    // release; pairs with acquire load in EtwHandle
    EtwRegHandle.Store(0, atomic.Release)
    // release; pairs with acquire loads in EtwProviderState
    EtwRegState.Store(u64(EtwStatusUnregistered), atomic.Release)
}

/// Acquires an active writer guard iff the ETW provider is registered and enabled, returning its non-zero
/// `REGHANDLE` (caller must invoke `EtwEndWrite` once finished) or `0` when inactive.
export EtwBeginWrite(): u64 {
    if !EtwIsEnabled() {
        return 0
    }
    for {
        // acquire; pairs with release updates on EtwRegState
        cur := EtwRegState.Load(atomic.Acquire)
        if (cur & EtwStateMask) != u64(EtwStatusRegistered) {
            return 0
        }
        if (cur >> 2) >= EtwMaxWriters {
            return 0
        }
        // acq_rel on success, acquire on failure; pairs with release transitions and unregister drain on EtwRegState
        res := EtwRegState.CompareExchange(cur, cur +% EtwWriterUnit, atomic.AcqRel, atomic.Acquire)
        if res.ok {
            h := EtwHandle()
            if h == 0 || !EtwIsEnabled() {
                EtwEndWrite()
                return 0
            }
            return h
        }
        atomic.Pause()
    }
}

/// Releases one active writer guard previously acquired via `EtwBeginWrite`.
export EtwEndWrite() {
    // release; pairs with acquire drain loop in EtwTryBeginUnregister
    _ = EtwRegState.FetchSub(EtwWriterUnit, atomic.Release)
}

/// Attempts to claim the transition from `EtwStatusRegistered` to `EtwStatusUnregistering`, drains all
/// active in-flight writers, and returns `some(handle)` (swapped to 0) on success or `none` if not registered.
export EtwTryBeginUnregister(): ?u64 {
    for {
        // acquire; pairs with release updates on EtwRegState
        cur := EtwRegState.Load(atomic.Acquire)
        if (cur & EtwStateMask) != u64(EtwStatusRegistered) {
            return none
        }
        next := (cur & ~EtwStateMask) | u64(EtwStatusUnregistering)
        // acq_rel on success, acquire on failure; pairs with release updates on EtwRegState
        res := EtwRegState.CompareExchange(cur, next, atomic.AcqRel, atomic.Acquire)
        if res.ok {
            break
        }
        atomic.Pause()
    }
    for {
        // acquire; pairs with release FetchSub in EtwEndWrite
        st := EtwRegState.Load(atomic.Acquire)
        if (st & ~EtwStateMask) == 0 {
            break
        }
        atomic.Pause()
    }
    // acq_rel; pairs with release store in EtwFinishRegister and acquire load in EtwHandle
    return some(EtwRegHandle.Swap(0, atomic.AcqRel))
}

/// Clears `EtwEnabledFlag` and transitions registration state from `EtwStatusUnregistering` to `EtwStatusUnregistered`.
export EtwFinishUnregister() {
    // release; pairs with acquire load in EtwIsEnabled
    EtwEnabledFlag.Store(0, atomic.Release)
    // release; pairs with acquire loads in EtwProviderState
    EtwRegState.Store(u64(EtwStatusUnregistered), atomic.Release)
}

/// Returns the current registered OS ETW `REGHANDLE`, or 0 when unregistered or on non-Windows.
export EtwHandle(): u64 {
    // acquire; pairs with release stores in EtwFinishRegister and EtwTryBeginUnregister
    return EtwRegHandle.Load(atomic.Acquire)
}

/// Returns true iff an active trace session has enabled the Octavian ETW provider.
export EtwIsEnabled(): bool {
    // acquire; pairs with release stores in EtwSetEnabled and EtwFinishUnregister
    return EtwEnabledFlag.Load(atomic.Acquire) != 0
}

/// Updates whether an active trace session has enabled the Octavian ETW provider (called by `EtwEnableCallback`).
export EtwSetEnabled(enabled: bool) {
    v: u32 = if enabled { 1 } else { 0 }
    // release; pairs with acquire load in EtwIsEnabled
    EtwEnabledFlag.Store(v, atomic.Release)
}

/// Records one OS `EventWrite` invocation (`is_load == true` for method-load, `false` for method-unload).
export EtwRecordWrite(is_load: bool) {
    // relaxed; monotonic telemetry counter read after operations complete
    _ = EtwWriteTotal.FetchAdd(1, atomic.Relaxed)
    if is_load {
        // relaxed; monotonic telemetry counter read after operations complete
        _ = EtwLoadTotal.FetchAdd(1, atomic.Relaxed)
    } else {
        // relaxed; monotonic telemetry counter read after operations complete
        _ = EtwUnloadTotal.FetchAdd(1, atomic.Relaxed)
    }
}

/// Returns the total number of OS `EventWrite` calls issued in this process.
export EtwWriteCount(): u64 {
    // acquire; pairs with relaxed/release updates before test assertions
    return EtwWriteTotal.Load(atomic.Acquire)
}

/// Returns the total number of OS `EventWrite` method-load events issued in this process.
export EtwLoadCount(): u64 {
    // acquire; pairs with relaxed/release updates before test assertions
    return EtwLoadTotal.Load(atomic.Acquire)
}

/// Returns the total number of OS `EventWrite` method-unload events issued in this process.
export EtwUnloadCount(): u64 {
    // acquire; pairs with relaxed/release updates before test assertions
    return EtwUnloadTotal.Load(atomic.Acquire)
}
