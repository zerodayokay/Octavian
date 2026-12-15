// Why: Supplies lock-free, allocation-free standard-error output and immediate process termination for the fault filter on macOS.
// What: `StdErrHandle`, `WriteDiag`, and `EndProcess`.
// How: Returns fd 2 for standard error and routes `write` (retrying only `EINTR`) and `exit` through a single audited Darwin libSystem helper without `Io` or heap allocation.

import std.raw

extern write(fd: i32, buf: *u8, n: uint): int
extern exit(status: i32)

const StdErrFd: u64 = 2

/// Returns standard error's descriptor, fd 2.
export StdErrHandle(): u64 {
    return StdErrFd
}

MacosFaultIoOp(exit_now: bool, h: u64, p: uint, n: int, status: u32) {
    unsafe "invariant: when !exit_now, write reads only [p, p + n) validated by WriteDiag's clamp on a live slice; when exit_now, exit terminates the process without dereferencing memory; established by: WriteDiag clamp and Darwin libSystem ABI" {
        if exit_now {
            exit(Trunc[i32](status))
            return
        }
        for {
            r := write(Trunc[i32](h), raw.FromAddr[u8](p), Cast[uint](n))
            if r >= 0 || raw.Read[i32](__error()) != MacErrIntr {
                break
            }
        }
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
    MacosFaultIoOp(false, h, raw.Addr(raw.Data(words)), n, 0)
}

/// Ends the process with `status`, allocating nothing.
export EndProcess(status: u32) {
    MacosFaultIoOp(true, 0, 0, 0, status)
}
