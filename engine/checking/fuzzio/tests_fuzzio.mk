// Why: REPRL wire framing, SHM edge tracking, output ring truncation, and cluster reset policy need unit verification.
// What: tests for FuzzIoSentinel, HELO/exec/status codecs, ShmCoverage, FuzzOutBuffer, ScriptRing, and ReprlResetPolicy.
// How: exercises valid and malformed frames, idempotent edge marking, circular overwrite, and reset intervals.

test "fuzzio layer witness, sentinel, and REPRL protocol framing" {
    Assert(Layer() > 0)
    Assert(FuzzIoSentinel == "OCT_CHECKING_FUZZIO_L3_56")
    Assert(ReprlCtrlInFd == 100 && ReprlCtrlOutFd == 101 && ReprlDataFd == 102 && ReprlFuzzOutFd == 103)
    Assert(ShmSize == 0x200000)

    helo := EncodeHelo()
    Assert(VerifyHelo(helo[..]))
    Assert(!VerifyHelo(b"HELL"))
    Assert(!VerifyHelo(b"HE"))

    cmd := EncodeExecCommand(0x1234_5678_9ABC)
    Assert(DecodeExecCommand(cmd[..]).Must() == 0x1234_5678_9ABC)
    Assert(DecodeExecCommand(b"nope").IsNone())
    Assert(DecodeExecCommand(b"noop12345678").IsNone())

    st := EncodeStatus(0x1234_0007)
    Assert(DecodeStatus(st[..]).Must() == 7)
    Assert(DecodeStatus(b"12").IsNone())
}

test "fuzzio ShmCoverage marks edges once, tracks count, and merges into seen bitmap" (sys: &System) {
    var seen := ShmCoverage.New(sys.arena, 256).Must()
    var run := ShmCoverage.New(sys.arena, 256).Must()
    Assert(seen.MaxEdges() == (256 - 4) * 8)
    Assert(seen.EdgeCount() == 0)

    Assert(run.MarkEdge(0))
    Assert(!run.MarkEdge(0))
    Assert(run.MarkEdge(13))
    Assert(run.MarkEdge(1999))
    // Out-of-bounds edge fails safely without panicking.
    Assert(!run.MarkEdge(999_999))
    Assert(run.EdgeCount() == 3)
    Assert(run.HasEdge(0) && run.HasEdge(13) && run.HasEdge(1999) && !run.HasEdge(1))

    Assert(seen.MergeNewEdges(&run) == 3)
    Assert(seen.EdgeCount() == 3)
    Assert(seen.MergeNewEdges(&run) == 0)

    run.Reset()
    Assert(run.EdgeCount() == 0 && !run.HasEdge(13))
    Assert(run.MarkEdge(13))
    Assert(run.MarkEdge(14))
    // Edge 13 already seen, only edge 14 is new.
    Assert(seen.MergeNewEdges(&run) == 1)
    Assert(seen.EdgeCount() == 4)
}

test "fuzzio FuzzOutBuffer, ScriptRing, and ReprlResetPolicy" (sys: &System) {
    var out := FuzzOutBuffer.New(sys.arena, 12).Must()
    Assert(out.WriteLine(b"hello"))
    Assert(out.WriteLine(b"world"))
    Assert(out.Bytes().Len() == 12)
    // Next write overflows safely and increments dropped count.
    Assert(!out.WriteLine(b"x"))
    Assert(out.DroppedBytes() == 2)
    out.Clear()
    Assert(out.Bytes().Len() == 0 && out.DroppedBytes() == 0)

    var ring := ScriptRing.New(sys.arena, 3)
    for s in [b"a", b"b", b"c", b"d"] {
        _ = ring.Push(sys.arena, s).Must()
    }
    Assert(ring.Len() == 3)
    Assert(ring.GetOldest(0).Must().bytes[0] == b"b" [0])
    Assert(ring.GetOldest(1).Must().bytes[0] == b"c" [0])
    Assert(ring.GetOldest(2).Must().bytes[0] == b"d" [0])
    Assert(ring.GetOldest(-1).IsNone() && ring.GetOldest(3).IsNone())

    var pol := ReprlResetPolicy.New(3)
    Assert(!pol.FinishExecution())
    Assert(!pol.FinishExecution())
    Assert(pol.FinishExecution())
    Assert(pol.cluster_resets == 1)
    pol.MarkClusterTainted()
    Assert(pol.FinishExecution())
    Assert(pol.cluster_resets == 2 && !pol.cluster_tainted)
}
