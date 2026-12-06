// Why: Provides Win32 ETW provider registration and JIT method load/unload event emission over `advapi32.dll`.
// What: `EtwProviderGuidStr`, `EtwRegResult`, `EtwRegister`, `EtwWriteMethod`, and `EtwUnregister`.
// How: Calls `EventRegister`, `EventWrite`, and `EventUnregister` through one audited boundary with packed `EVENT_DATA_DESCRIPTOR` payloads and clamped/NUL-terminated method names.

import std.raw

// ULONG EVNTAPI EventRegister(LPCGUID ProviderId, PENABLECALLBACK EnableCallback, PVOID CallbackContext, PREGHANDLE RegHandle)
extern EventRegister(provider_id: *u8, enable_callback: uint, callback_ctx: *u8, reg_handle: *u64): u32

// ULONG EVNTAPI EventWrite(REGHANDLE RegHandle, PCEVENT_DESCRIPTOR EventDescriptor, ULONG UserDataCount, PEVENT_DATA_DESCRIPTOR UserData)
extern EventWrite(reg_handle: u64, descriptor: *u64, user_data_count: u32, user_data: *u64): u32

// ULONG EVNTAPI EventUnregister(REGHANDLE RegHandle)
extern EventUnregister(reg_handle: u64): u32

/// Canonical Octavian JIT ETW provider GUID string (`{4F435441-5649-414E-974A-495445545731}`).
export const EtwProviderGuidStr: str = "{4F435441-5649-414E-974A-495445545731}"

// Little-endian GUID bytes for {4F435441-5649-414E-974A-495445545731}, packed into two aligned u64 words.
const EtwGuidWord0: u64 = 0x414E_5649_4F43_5441
const EtwGuidWord1: u64 = 0x3157_5445_5449_4A97

const EtwEventIdMethodLoad: u64 = 1
const EtwEventIdMethodUnload: u64 = 2
const EtwEventVersion: u64 = 1
const EtwTraceLevelInfo: u64 = 4
const EtwOpcodeStart: u64 = 1
const EtwOpcodeStop: u64 = 2
const EtwTaskMethod: u64 = 1
const EtwKeywordJit: u64 = 1
const EtwMaxNameBytes: int = 255

/// Result of registering the Octavian ETW provider.
export struct EtwRegResult {
    /// True iff registration succeeded (or is a no-op on non-Windows).
    export ok: bool
    /// Non-zero OS `REGHANDLE` on Windows, or 0 on failure / non-Windows.
    export handle: u64
    /// OS status code (Win32 error code on Windows, 0 on success or non-Windows).
    export os_err: i64
}

enum WinEtwKind {
    Register
    Write
    Unregister
}

// Single audited Win32 advapi32 ETW boundary (`EventRegister`, `EventWrite`, `EventUnregister`).
WinEtwOp(
    kind: WinEtwKind,
    handle: u64,
    enable_callback: uint,
    word0: u64,
    code_addr: u64,
    code_size: u32,
    code_index: u32,
    name_buf: []u8,
    name_len: int,
): (status: u32, reg_handle: u64) {
    var status: u32 = 0
    var reg_handle: u64 = 0
    unsafe "invariant: Register passes 16-byte stack GUID and writable stack reg_handle; Write passes 16-byte EVENT_DESCRIPTOR and 4 EVENT_DATA_DESCRIPTORs pointing solely to live stack locals and clamped name_buf[0..name_len+1]; Unregister consumes a non-zero REGHANDLE returned by EventRegister; established by: local buffers, caller validation, and Win32 evntprov ABI" {
        match kind {
            .Register {
                guid: [2]u64 = [EtwGuidWord0, EtwGuidWord1]
                status = EventRegister(
                    raw.PtrCast[u64, u8](raw.Of(&guid[0])),
                    enable_callback,
                    raw.Null[u8](),
                    raw.OfMut(mut reg_handle),
                )
            }
            .Write {
                desc: [2]u64 = [word0, EtwKeywordJit]
                var addr_val: u64 = code_addr
                var size_val: u32 = code_size
                var cidx_val: u32 = code_index
                var data_descs: [8]u64 = [0; 8]
                data_descs[0] = u64(raw.Addr(raw.Of(&addr_val)))
                data_descs[1] = 8
                data_descs[2] = u64(raw.Addr(raw.Of(&size_val)))
                data_descs[3] = 4
                data_descs[4] = u64(raw.Addr(raw.Of(&cidx_val)))
                data_descs[5] = 4
                data_descs[6] = u64(raw.Addr(raw.Data(name_buf)))
                data_descs[7] = Trunc[u64](name_len + 1)
                status = EventWrite(handle, raw.Of(&desc[0]), 4, raw.Of(&data_descs[0]))
            }
            .Unregister {
                status = EventUnregister(handle)
            }
        }
    }
    return (status: status, reg_handle: reg_handle)
}

/// Registers the Octavian ETW provider with Windows via `advapi32!EventRegister`.
/// `enable_callback` is either 0 (no callback) or the address of a Win64 `PENABLECALLBACK` routine.
export EtwRegister(enable_callback: uint): EtwRegResult {
    empty: [0]u8 = []
    res := WinEtwOp(WinEtwKind.Register, 0, enable_callback, 0, 0, 0, 0, empty[..], 0)
    if res.status != 0 || res.reg_handle == 0 {
        return EtwRegResult(ok: false, handle: 0, os_err: i64(res.status))
    }
    return EtwRegResult(ok: true, handle: res.reg_handle, os_err: 0)
}

/// Emits one ETW method-load (`is_load == true`) or method-unload (`is_load == false`) event via `advapi32!EventWrite`
/// Returns 0 on success, -1 on invalid arguments before calling the OS, or the
/// Win32 error code returned by `EventWrite`.
export EtwWriteMethod(handle: u64, is_load: bool, code_addr: u64, code_size: u32, code_index: u32, name: str): i64 {
    if handle == 0 || code_addr == 0 || code_size == 0 {
        return -1
    }
    ev_id := if is_load { EtwEventIdMethodLoad } else { EtwEventIdMethodUnload }
    opcode := if is_load { EtwOpcodeStart } else { EtwOpcodeStop }
    word0 := ev_id | (EtwEventVersion << 16) | (EtwTraceLevelInfo << 32) | (opcode << 40) | (EtwTaskMethod << 48)

    src := name.AsBytes()
    var name_buf: [EtwMaxNameBytes + 1]u8 = [0; EtwMaxNameBytes + 1]
    var name_len := 0
    limit := if src.Len() < EtwMaxNameBytes { src.Len() } else { EtwMaxNameBytes }
    for name_len < limit {
        b := src[name_len]
        if b == 0 {
            break
        }
        name_buf[name_len] = b
        name_len += 1
    }
    name_buf[name_len] = 0
    res := WinEtwOp(WinEtwKind.Write, handle, 0, word0, code_addr, code_size, code_index, name_buf[..], name_len)
    return i64(res.status)
}

/// Unregisters a previously registered Octavian ETW provider handle via `advapi32!EventUnregister`.
/// Returns false if `handle == 0` or if the OS reports an error.
export EtwUnregister(handle: u64): bool {
    if handle == 0 {
        return false
    }
    empty: [0]u8 = []
    return WinEtwOp(WinEtwKind.Unregister, handle, 0, 0, 0, 0, 0, empty[..], 0).status == 0
}
