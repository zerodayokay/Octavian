// Why: Supplies lock-free, allocation-free standard-error output and process termination for the fault filter on Windows.
// What: `StdErrHandle`, `WriteDiag`, and `EndProcess`.
// How: Obtains `STD_ERROR_HANDLE` before entering the filter and performs `WriteFile` / `TerminateProcess` via one audited Win32 boundary that avoids heap allocation and exit routines.

import std.raw

enum WinFaultIoKind {
    StdErr
    Write
    Exit
}

// Single audited Win32 fault-filter I/O boundary (`GetStdHandle`, `WriteFile`, `TerminateProcess`).
WinFaultIoOp(kind: WinFaultIoKind, h: u64, words: []u64, n: int, status: u32): u64 {
    var out: u64 = 0
    unsafe "invariant: StdErr reads STD_ERROR_HANDLE without dereferencing memory; Write passes live slice words[0..n) clamped by WriteDiag and live local written u32; Exit calls TerminateProcess on the constant current-process pseudo-handle without dereferencing memory; established by: WriteDiag bounds clamp and Win32 kernel32 ABI" {
        match kind {
            .StdErr {
                out = u64(GetStdHandle(StdErrorHandle))
            }
            .Write {
                var written: u32 = 0
                _ = WriteFile(
                    Trunc[uint](h),
                    raw.PtrCast[u64, u8](raw.Data(words)),
                    Trunc[u32](n),
                    raw.OfMut(mut written),
                    raw.Null[u8](),
                )
            }
            .Exit {
                _ = TerminateProcess(CurrentProcess, status)
            }
        }
    }
    return out
}

/// Returns standard error's handle through `GetStdHandle(STD_ERROR_HANDLE)`; called once at cluster creation, outside
/// the fault filter.
export StdErrHandle(): u64 {
    empty: [0]u64 = []
    return WinFaultIoOp(WinFaultIoKind.StdErr, 0, empty[..], 0, 0)
}

/// Writes the first `len` bytes of `words`, a fault sink's preallocated diagnostic buffer, to handle `h` with one
/// `WriteFile`; runs inside the fault filter.
export WriteDiag(h: u64, words: []u64, len: int) {
    cap := words.Len() * 8
    n := if len < 0 { 0 } else if len > cap { cap } else { len }
    if h == 0 || Trunc[uint](h) == InvalidHandleValue || n == 0 {
        return
    }
    _ = WinFaultIoOp(WinFaultIoKind.Write, h, words, n, 0)
}

/// Ends the process with `status` through `TerminateProcess` on the current-process pseudo-handle, allocating nothing
/// and running no exit routine; returns only if the OS refuses.
export EndProcess(status: u32) {
    empty: [0]u64 = []
    _ = WinFaultIoOp(WinFaultIoKind.Exit, 0, empty[..], 0, status)
}
