// Why: Queries Windows process mitigation policies to detect when dynamic code generation or Control Flow Guard requires Ray-only lockdown.
// What: `JitLockdown`.
// How: Calls `GetProcessMitigationPolicy` for dynamic-code and CFG policies and defaults to lockdown if either policy is active or unavailable.

import std.raw

// PROCESS_MITIGATION_POLICY selectors and flag masks from winnt.h.
const MitigationDynamicCode: u32 = 2
const MitigationCfg: u32 = 7
const MitigationProhibitDynamicCode: u32 = 1
const MitigationEnableCfg: u32 = 1

extern GetProcessMitigationPolicy(process: uint, policy: u32, flags: *u32, size: uint): i32

MitigationRequiresLockdown(dynamic: u32, cfg: u32): bool {
    return (dynamic & MitigationProhibitDynamicCode) != 0 || (cfg & MitigationEnableCfg) != 0
}

MitigationFlags(policy: u32): ?u32 {
    var flags: u32 = 0
    var ok: i32 = 0
    unsafe "invariant: the queried policy structure is one DWORD and the call can write only the live local; established by: winnt.h's dynamic-code and CFG policy declarations and the callers' selectors" {
        ok = GetProcessMitigationPolicy(CurrentProcess, policy, raw.OfMut(mut flags), 4)
    }
    return if ok == 0 { none } else { some(flags) }
}

/// Reports whether process mitigation policy requires new clusters to be Ray-only. An unavailable policy answer requires lockdown.
/// CFG also requires lockdown because dual-mapped code views do not yet register CFG valid call targets.
export JitLockdown(): bool {
    dynamic := MitigationFlags(MitigationDynamicCode) else { return true }
    cfg := MitigationFlags(MitigationCfg) else { return true }
    return MitigationRequiresLockdown(dynamic, cfg)
}
