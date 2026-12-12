// Why: Hosts choose whether to expose a console and where to send each stream.
// What: Cover opt-in, stream order, exception handling and UTF-8 conversion.
// How: Enter a bare agent and inspect the buffers before and after a checkpoint.

CheckConsole(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "print(typeof console)", "undefined\n"))
    w.InstallConsole() else {
        p.That(false)
        return
    }
    var sc := w.env.scratch.Sub() else {
        p.That(false)
        return
    }
    defer sc.Free()
    _ = w.Eval("log.js", """
        console.info(Symbol('ok'), 42)
        console.debug()
        console.assert()
        console.assert(false, 0)
        const bad = { toString() { console.warn('inside'); throw 1 } }
        console.assert(true, bad)
        try { console.warn('lost', bad) } catch (e) { print(e) }
        console.error('x' + String.fromCharCode(0xd800))
        Promise.resolve().then(() => console.log('done'))
        """) else {
        p.That(false)
        return
    }
    p.That((w.OutputText(&sc) else { "" }) == "Symbol(ok) 42\n\n1\n")
    p.That((w.DiagnosticText(&sc) else { "" }) == "Assertion failed\nAssertion failed: 0\ninside\nx�\n")
    w.ClearOutput()
    p.That(w.Output().Len() == 0)
    w.MicrotaskCheckpoint() else {
        p.That(false)
        return
    }
    p.That((w.OutputText(&sc) else { "" }) == "done\n")
    p.That((w.DiagnosticText(&sc) else { "error" }) == "")
}

test "an opt-in console keeps complete lines on separate streams" (sys: &System) {
    Assert(RunInside(sys, CheckConsole))
}
