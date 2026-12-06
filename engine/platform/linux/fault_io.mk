// Why: Supplies lock-free, allocation-free standard-error output and immediate process termination for the fault filter on Linux.
// What: `StdErrHandle`, `WriteDiag`, and `EndProcess`.
// How: Returns fd 2 for standard error and routes `write` (retrying only `EINTR`) and `exit_group` through a single audited Linux syscall helper without `Io` or heap allocation.

import std.linux
import std.raw

const SysWrite: uint = 1
const SysExitGroup: uint = 231
const StdErrFd: u64 = 2

/// Returns standard error's descriptor, fd 2 (no OS call needed on Linux).
export StdErrHandle(): u64 {
    return StdErrFd
}

// Single audited Linux fault-filter syscall helper (`write` / `exit_group`).
LinuxFaultIoOp(exit_now: bool, h: u64, p: uint, n: int, status: u32) {
    unsafe "invariant: when !exit_now, write (x86_64 call 1) reads only [p, p + n) validated by WriteDiag's clamp on a live slice; when exit_now, exit_group (call 231) ends every thread without dereferencing memory; established by: WriteDiag clamp and Linux x86_64 syscall ABI" {
        if exit_now {
            _ = linux.Syscall(SysExitGroup, uint(status), 0, 0, 0, 0, 0)
            return
        }
        for linux.Syscall(SysWrite, Trunc[uint](h), p, Cast[uint](n), 0, 0, 0).errno == ErrIntr {}
    }
}

/// Writes the first `len` bytes of `words`, a fault sink's preallocated diagnostic buffer, to descriptor `h` with one
/// `write`, retried only on EINTR; runs inside the fault filter.
export WriteDiag(h: u64, words: []u64, len: int) {
    cap := words.Len() * 8
    n := if len < 0 { 0 } else if len > cap { cap } else { len }
    if n == 0 {
        return
    }
    LinuxFaultIoOp(false, h, raw.Addr(raw.Data(words)), n, 0)
}

/// Ends the process with `status` through `exit_group`, allocating nothing and running no exit routine;
/// returns only if the kernel refuses.
export EndProcess(status: u32) {
    LinuxFaultIoOp(true, 0, 0, 0, status)
}
