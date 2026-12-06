// Why: Wraps Win32 Control Flow Guard call-target registration and dynamic function-table callback APIs behind validated, allocation-free boundaries.
// What: `MaxCallTargets`, `RegBadArgs`, `RegOsFailed`, `RegError`, `UnwindTable`, `SetValidCallTargets`, `InstallUnwindCallback`, and `DeleteUnwindTable`.
// How: Validates region alignment, non-wrapping bounds, sorted offsets, and external callback addresses before calling `SetProcessValidCallTargets`, `RtlInstallFunctionTableCallback`, or `RtlDeleteFunctionTable`, converting OS refusals into error values.

import std.raw

// BOOL SetProcessValidCallTargets(HANDLE hProcess, PVOID VirtualAddress, SIZE_T RegionSize, ULONG NumberOfOffsets,
// PCFG_CALL_TARGET_INFO OffsetInformation); kernelbase.dll only (`windows/kernelbase.def`).
extern SetProcessValidCallTargets(process: uint, base: *u8, size: uint, count: u32, info: *u64): i32
// NTSYSAPI BOOLEAN RtlInstallFunctionTableCallback(DWORD64 TableIdentifier, DWORD64 BaseAddress, DWORD Length,
// PGET_RUNTIME_FUNCTION_CALLBACK Callback, PVOID Context, PCWSTR OutOfProcessCallbackDll); kernel32.dll.
extern RtlInstallFunctionTableCallback(id: u64, base: u64, len: u32, callback: uint, context: *u8, dll: *u16): u8
// NTSYSAPI BOOLEAN RtlDeleteFunctionTable(PRUNTIME_FUNCTION FunctionTable); kernel32.dll.
extern RtlDeleteFunctionTable(table: uint): u8

// CFG_CALL_TARGET_INFO is { ULONG_PTR Offset; ULONG_PTR Flags; } (winnt.h): two words per entry.
const CfgCallTargetValid: u64 = 0x1
// The call targets "should be 16-byte aligned and in ascending order" (SetProcessValidCallTargets's page).
const CfgTargetAlign: u64 = 16
const RegPageBytes: u64 = 4096
// A callback table's identifier "must have its two low-order bits set" (RtlInstallFunctionTableCallback's page).
const UnwindIdTag: u64 = 0x3
// RtlInstallFunctionTableCallback's Length is a DWORD.
const MaxUnwindBytes: u64 = 0xFFFF_FFFF
const AddrMax: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// The most call targets one SetValidCallTargets call takes: installing one function registers the entry stub
/// and C ABI entries only, matching the wrapper's on-stack CFG_CALL_TARGET_INFO array.
export const MaxCallTargets: int = 64

/// The registration wrapper refused its arguments before any OS call. Registration requires a nonempty,
/// nonwrapping region with a page-aligned base. CFG also requires a page-aligned length and one to MaxCallTargets
/// strictly ascending, 16-byte-aligned offsets. Unwind requires a DWORD region length and a non-null callback outside
/// the region.
export error RegBadArgs

/// The OS refused a registration call. `code` is GetLastError for SetValidCallTargets and 0 for unwind
/// registrations, whose calls report only a BOOLEAN.
export error RegOsFailed(code: i64)

/// The errors of the CFG and unwind registration calls.
export type RegError = RegBadArgs | RegOsFailed

/// One unwind callback registration this module installed. Its private field is the callback's tagged
/// identifier. DeleteUnwindTable consumes it exactly once.
export linear struct UnwindTable {
    id: u64
}

/// Reports whether the region is nonempty, has a page-aligned base, and does not wrap the address space.
RegRegionOk(base: u64, len: u64): bool {
    return base != 0 && (base & (RegPageBytes -% 1)) == 0 && len != 0 && len <= AddrMax -% base
}

/// Reports whether every offset lies inside a region of `len` bytes, 16-byte aligned and strictly ascending, and the
/// count is 1 to MaxCallTargets.
CallTargetsOk(len: u64, offsets: []u64): bool {
    n := offsets.Len()
    if n == 0 || n > MaxCallTargets {
        return false
    }
    var i := 0
    for i < n {
        off := offsets[i]
        if off >= len || (off & (CfgTargetAlign -% 1)) != 0 || (i > 0 && off <= offsets[i - 1]) {
            return false
        }
        i += 1
    }
    return true
}

/// Reports whether InstallUnwindCallback takes these arguments: a region RegRegionOk takes, at most a DWORD long, and
/// a non-null callback outside the region.
UnwindArgsOk(base: u64, len: u64, callback: u64): bool {
    return RegRegionOk(base, len) && len <= MaxUnwindBytes && callback != 0 && callback -% base >= len
}

enum WinCodeRegKind {
    CfgTargets
    InstallCallback
    DeleteTable
}

// Single audited Win32 code-registration boundary (`SetProcessValidCallTargets`, `RtlInstallFunctionTableCallback`,
// `RtlDeleteFunctionTable`).
WinCodeRegOp(
    kind: WinCodeRegKind,
    base: u64,
    len: u64,
    arg: u64,
    count: u32,
    info: mut []u64,
): (ok: bool, err: u32) {
    var ok := false
    var err: u32 = 0
    unsafe "invariant: CfgTargets passes validated page-aligned [base, base + len) and live local info[0..2*count) with GetLastError read before any suspension (CS44); InstallCallback passes validated tagged id, DWORD len, and non-null callback outside [base, base + len); DeleteTable passes the private linear UnwindTable id exactly once; established by: RegRegionOk, CallTargetsOk, UnwindArgsOk, and linear UnwindTable" {
        match kind {
            .CfgTargets {
                res := SetProcessValidCallTargets(
                    CurrentProcess,
                    raw.FromAddr[u8](Trunc[uint](base)),
                    Trunc[uint](len),
                    count,
                    raw.DataMut(info),
                )
                ok = res != 0
                if !ok {
                    err = GetLastError()
                }
            }
            .InstallCallback {
                res := RtlInstallFunctionTableCallback(
                    base | UnwindIdTag,
                    base,
                    Trunc[u32](len),
                    Trunc[uint](arg),
                    raw.Null[u8](),
                    raw.Null[u16](),
                )
                ok = res != 0
            }
            .DeleteTable {
                res := RtlDeleteFunctionTable(Trunc[uint](arg))
                ok = res != 0
            }
        }
    }
    return (ok: ok, err: err)
}

/// Marks each of `offsets` in this process's executable region `[base, base + len)` a valid CFG call target (`valid`)
/// or revokes it (`!valid`), with one SetProcessValidCallTargets call.
/// Only `oct_jit.rt` may call this outside a test block.
export SetValidCallTargets(base: u64, len: u64, offsets: []u64, valid: bool): RegError!void {
    if !RegRegionOk(base, len) || (len & (RegPageBytes -% 1)) != 0 || !CallTargetsOk(len, offsets) {
        fail RegBadArgs
    }
    flags := if valid { CfgCallTargetValid } else { 0 }
    n := offsets.Len()
    var info: [2 * MaxCallTargets]u64 = [0; 2 * MaxCallTargets]
    var i := 0
    for i < n {
        info[2 * i] = offsets[i]
        info[2 * i + 1] = flags
        i += 1
    }
    res := WinCodeRegOp(WinCodeRegKind.CfgTargets, base, len, 0, Trunc[u32](n), mut info[..])
    if !res.ok {
        fail RegOsFailed(code: i64(res.err))
    }
}

/// Installs `callback`, the address of `oct_jit.rt`'s unwind callback taken as a word, as the function-table
/// callback for the code region `[base, base + len)` with one RtlInstallFunctionTableCallback call.
/// Only `oct_jit.rt` may call this outside a test block.
export InstallUnwindCallback(base: u64, len: u64, callback: u64): RegError!UnwindTable {
    if !UnwindArgsOk(base, len, callback) {
        fail RegBadArgs
    }
    var empty: [0]u64 = []
    res := WinCodeRegOp(WinCodeRegKind.InstallCallback, base, len, callback, 0, mut empty[..])
    if !res.ok {
        fail RegOsFailed(code: 0)
    }
    return UnwindTable(id: base | UnwindIdTag)
}

/// Removes a callback unwind table with one RtlDeleteFunctionTable call, consuming the registration.
/// Only `oct_jit.rt` may call this outside a test block.
export DeleteUnwindTable(t: UnwindTable): bool {
    UnwindTable(id) := t
    var empty: [0]u64 = []
    return WinCodeRegOp(WinCodeRegKind.DeleteTable, 0, 0, id, 0, mut empty[..]).ok
}
