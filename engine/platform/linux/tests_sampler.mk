// Why: Verifies that Linux thread-sampler stubs fail cleanly with `ENOSYS` and `CaptureTaskStackBounds` runs without panicking.
// What: One `test` block exercising all exported sampler stub functions on Linux.
// How: Calls each stub with synthetic handles and buffers and asserts `os_err == 38` and zeroed results.

test "linux native sampler stubs are safe no-ops" {
    Assert(CurrentThreadIdTeb() == 0)
    h := OpenSampleThread(1234)
    Assert(!h.ok && h.handle == 0 && h.os_err == 38)
    s := SuspendSampleThread(1)
    Assert(!s.ok && s.prev_count == 0 && s.os_err == 38)
    ctx := GetSampleThreadContext(1)
    Assert(!ctx.ok && ctx.os_err == 38)
    r := ResumeSampleThread(1)
    Assert(!r.ok && r.prev_count == 0 && r.os_err == 38)
    Assert(!CloseSampleThread(1))
    b := CaptureTaskStackBounds()
    var dst: [64]u8 = [0; 64]
    snap := SampleSuspendedThread(1, &b, mut dst[..])
    Assert(!snap.ok && snap.stack_copied == 0 && snap.os_err == 38)
}
