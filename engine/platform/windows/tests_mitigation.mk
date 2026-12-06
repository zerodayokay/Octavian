// Why: Verifies Windows process-mitigation bit detection and live dynamic-code policy lockdown reporting.
// What: Two `test` blocks checking `MitigationRequiresLockdown` truth tables and `JitLockdown()` after setting `ProcessDynamicCodePolicy`.
// How: Exercises bit combinations directly and flips `MitigationProhibitDynamicCode` via `SetProcessMitigationPolicy` in the isolated test process.

import std.raw

extern SetProcessMitigationPolicy(policy: u32, flags: *u32, size: uint): i32

test "windows lockdown uses the two enforcing mitigation bits" {
    Assert(!MitigationRequiresLockdown(0, 0))
    Assert(MitigationRequiresLockdown(1, 0))
    Assert(MitigationRequiresLockdown(0, 1))
    Assert(MitigationRequiresLockdown(1, 1))
    Assert(!MitigationRequiresLockdown(8, 16))
}

test "windows lockdown detects dynamic-code prohibition set before the first cluster" {
    var flags := MitigationProhibitDynamicCode
    var ok: i32 = 0
    unsafe "invariant: SetProcessMitigationPolicy reads one DWORD from the live local for the dynamic-code policy; established by: winnt.h and the arguments below; the isolated test process owns the policy change" {
        ok = SetProcessMitigationPolicy(MitigationDynamicCode, raw.OfMut(mut flags), 4)
    }
    Assert(ok != 0)
    policy := MitigationFlags(MitigationDynamicCode) else {
        Assert(false)
        return
    }
    Assert((policy & MitigationProhibitDynamicCode) != 0)
    Assert(JitLockdown())
}
