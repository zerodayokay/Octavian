// Gate tests for D3 (Debugger Polish 1 & 3 in CDP Inspector):
// - `Debugger.setBreakpointsActive({ active: false })` skips user breakpoints while still pausing on
//   explicit `debugger;` statements and `Debugger.stepOver`, then re-enables cleanly on `active: true`.
// - `Debugger.evaluateOnCallFrame` binds live frame 0 & caller frame 1 locals, propagates writes back,
//   and returns a CDP error on invalid `callFrameId`.

import octavian

CountMessagesContaining(msgs: []str, needle: str): u32 {
    var count: u32 = 0
    for m in msgs {
        if ContainsSubstr(m, needle) {
            count = count +% 1
        }
    }
    return count
}

BodyCdpBreakpointsActiveAndFrameEval(w: mut octavian.Inside, c_ref: mut &InspCase) {
    p := c_ref.probe
    var ar := c_ref.a.Sub() else {
        p.Check(false)
        return
    }
    defer ar.Free()

    var sess := CdpSession.New(&ar, 1)
    var sink := BufferCdpSink.New(&ar)

    sess.HandleMessage(w, "{\"id\":1,\"method\":\"Debugger.enable\"}", mut sink)
    src := "function work(n) {\n  let x = n + 1;\n  debugger;\n  let y = x * 3;\n  return y;\n}\nfunction driver(k) {\n  let outerTag = k * 10;\n  return work(k) + outerTag;\n}\ndriver(4);\n"
    rec := sess.CompileScript(w, "bp_active.js", src, none, mut sink) else {
        p.Check(false)
        return
    }

    // Set user breakpoints on 0-based line 1 (`let x = n + 1;`) and line 3 (`let y = x * 3;`).
    sess.HandleMessage(
        w,
        "{\"id\":2,\"method\":\"Debugger.setBreakpointByUrl\",\"params\":{\"url\":\"bp_active.js\",\"lineNumber\":1,\"columnNumber\":0}}",
        mut sink,
    )
    sess.HandleMessage(
        w,
        "{\"id\":3,\"method\":\"Debugger.setBreakpointByUrl\",\"params\":{\"url\":\"bp_active.js\",\"lineNumber\":3,\"columnNumber\":0}}",
        mut sink,
    )
    p.Check(FindMessageContaining(sink.Messages(), "\"breakpointId\":\"bp-1\"").IsSome())
    p.Check(FindMessageContaining(sink.Messages(), "\"breakpointId\":\"bp-2\"").IsSome())

    // Disable user breakpoints via CDP!
    sess.HandleMessage(
        w,
        "{\"id\":4,\"method\":\"Debugger.setBreakpointsActive\",\"params\":{\"active\":false}}",
        mut sink,
    )
    sink.Clear()

    // While breakpoints_active == false:
    // - Line 1 (`bp-1`) MUST be skipped!
    // - Line 2 (`debugger;`) MUST pause!
    // - Inside pause 0: read & mutate frame 0 `x`, read frame 1 `outerTag`, verify invalid frame `"99"` errors,
    //   then `Debugger.stepOver` MUST still pause on line 3 (`let y = x * 3;`)!
    // - Inside pause 1: verify `x` is 20, then `Debugger.resume`!
    var drv := QueuePauseDriver.New(&ar)
    drv.Push("{\"id\":10,\"method\":\"Debugger.evaluateOnCallFrame\",\"params\":{\"callFrameId\":\"0\",\"expression\":\"x\"}}") else {
        p.Check(false)
        return
    }
    drv.Push("{\"id\":11,\"method\":\"Debugger.evaluateOnCallFrame\",\"params\":{\"callFrameId\":\"1\",\"expression\":\"outerTag\"}}") else {
        p.Check(false)
        return
    }
    drv.Push("{\"id\":12,\"method\":\"Debugger.evaluateOnCallFrame\",\"params\":{\"callFrameId\":\"0\",\"expression\":\"x = 20\"}}") else {
        p.Check(false)
        return
    }
    drv.Push("{\"id\":13,\"method\":\"Debugger.evaluateOnCallFrame\",\"params\":{\"callFrameId\":\"99\",\"expression\":\"1\"}}") else {
        p.Check(false)
        return
    }
    drv.Push("{\"id\":14,\"method\":\"Debugger.stepOver\"}") else {
        p.Check(false)
        return
    }
    drv.Push("{\"id\":15,\"method\":\"Debugger.evaluateOnCallFrame\",\"params\":{\"callFrameId\":\"0\",\"expression\":\"x\"}}") else {
        p.Check(false)
        return
    }
    drv.Push("{\"id\":16,\"method\":\"Debugger.resume\"}") else {
        p.Check(false)
        return
    }

    val1 := sess.RunCompiledScript(w, &rec, mut sink, mut drv) else {
        p.Check(false)
        return
    }
    // Mutated x = 20 -> y = 60 -> + outerTag(40) = 100!
    p.Check(octavian.ValueIsInt32(val1) && octavian.ValueUnboxInt32(val1) == 100)
    // Exactly 2 pauses: `debugger;` (line 2) + `stepOver` (line 3); `bp-1` (line 1) was skipped!
    p.Check(CountMessagesContaining(sink.Messages(), "\"Debugger.paused\"") == 2)
    p.Check(FindMessageContaining(sink.Messages(), "\"id\":10,\"result\":{\"result\":{\"type\":\"number\",\"value\":5").IsSome())
    p.Check(FindMessageContaining(sink.Messages(), "\"id\":11,\"result\":{\"result\":{\"type\":\"number\",\"value\":40").IsSome())
    p.Check(FindMessageContaining(sink.Messages(), "\"id\":12,\"result\":{\"result\":{\"type\":\"number\",\"value\":20").IsSome())
    p.Check(FindMessageContaining(sink.Messages(), "\"id\":13,\"error\":").IsSome())
    p.Check(FindMessageContaining(sink.Messages(), "\"id\":15,\"result\":{\"result\":{\"type\":\"number\",\"value\":20").IsSome())

    // Now re-enable user breakpoints (`active: true`) -> ALL 3 stops (`bp-1`, `debugger;`, `bp-2`) must pause!
    sess.HandleMessage(
        w,
        "{\"id\":20,\"method\":\"Debugger.setBreakpointsActive\",\"params\":{\"active\":true}}",
        mut sink,
    )
    sink.Clear()
    var drv2 := QueuePauseDriver.New(&ar)
    drv2.Push("{\"id\":21,\"method\":\"Debugger.resume\"}") else {
        p.Check(false)
        return
    }
    drv2.Push("{\"id\":22,\"method\":\"Debugger.resume\"}") else {
        p.Check(false)
        return
    }
    drv2.Push("{\"id\":23,\"method\":\"Debugger.resume\"}") else {
        p.Check(false)
        return
    }
    val2 := sess.RunCompiledScript(w, &rec, mut sink, mut drv2) else {
        p.Check(false)
        return
    }
    // Unmutated x = 5 -> y = 15 -> + outerTag(40) = 55!
    p.Check(octavian.ValueIsInt32(val2) && octavian.ValueUnboxInt32(val2) == 55)
    p.Check(CountMessagesContaining(sink.Messages(), "\"Debugger.paused\"") == 3)

    sess.ReleaseAllRemoteObjects(w.EnvMut())
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "CDP setBreakpointsActive skips user breakpoints while honoring debugger, stepOver, and frame locals" (sys: &System) {
    Assert(RunInspCase(sys, BodyCdpBreakpointsActiveAndFrameEval))
}
