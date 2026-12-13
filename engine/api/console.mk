// Why: A command-line program can send results and diagnostics to different streams.
// What: An opt-in console and the common line writer for console methods and print.
// How: Convert one argument at a time from the rooted call frame. Only append
// the complete line after all conversions return, including reentrant calls.

import oct_exec.builtins.symbol
import oct_exec.runtime
import oct_heap.word
import oct_object.realm
import oct_platform.vm

const NativeConsoleLog: u32 = 53
const NativeConsoleError: u32 = 54
const NativeConsoleAssert: u32 = 55

/// Install the shell's six logging methods in the active realm. Embedders
/// that provide their own console can leave this out.
export Inside.InstallConsole(mut self): vm.Error!void {
    obj := runtime.OrdinaryCreateFromConstructor(mut self.env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        fail vm.RangeError
    }
    t := runtime.ReserveTopWith(mut self.env, &[obj]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    for name in ["log", "info", "debug"] {
        try DefineHostOn(mut self.env, &t, name, NativeConsoleLog, 0)
    }
    for name in ["warn", "error"] {
        try DefineHostOn(mut self.env, &t, name, NativeConsoleError, 0)
    }
    try DefineHostOn(mut self.env, &t, "assert", NativeConsoleAssert, 1)
    atom := try Atom(mut self.env, "console")
    try DefineGlobal(mut self.env, atom, t.Load(&*self.env.vs, 0))
}

/// Read warnings, errors and failed assertions before ClearOutput clears both streams.
export Inside.DiagnosticText(&self, a: &Arena): OutOfMemory!str from self, a {
    bytes := self.env.jobs.console_errors.Items()
    return str.From(bytes) else { try CopyOutputText(a, bytes) }
}

enum Stream {
    Print
    Log
    Diagnostic
    Assertion
}

HostConsoleLog(env: mut runtime.Env, fp: u64): word.Value {
    return WriteLine(env, fp, Stream.Log)
}

HostConsoleError(env: mut runtime.Env, fp: u64): word.Value {
    return WriteLine(env, fp, Stream.Diagnostic)
}

HostConsoleAssert(env: mut runtime.Env, fp: u64): word.Value {
    if runtime.ArgCount(&*env, fp) != 0 && runtime.ToBoolean(env, runtime.Arg(&*env, fp, 0)) == word.True {
        return word.Undefined
    }
    return WriteLine(env, fp, Stream.Assertion)
}

const Space: u8 = 0x20
const LineFeed: u8 = 0x0a
const InterruptMask: u32 = 4095

AppendString(env: mut runtime.Env, line: mut List[u8], s: word.Value): vm.Error!void {
    flat := try env.s.Flatten(word.RefIndex(s))
    cells := env.s.Cells()
    span := cells.SpanOf(flat) else { fail vm.RangeError }
    bytes := cells.SpanBytes(span) else { fail vm.RangeError }
    try line.Extend(bytes)
}

WriteLine(env: mut runtime.Env, fp: u64, stream: Stream): word.Value {
    var sc := env.scratch.Sub() else { return runtime.InternalIn(env) }
    defer sc.Free()
    var line := List[u8].New(&sc)
    n := runtime.ArgCount(&*env, fp)
    if stream == Stream.Assertion {
        prefix := if n > 1 { b"Assertion failed:" } else { b"Assertion failed" }
        line.Extend(prefix) else { return runtime.InternalIn(env) }
    }
    for i in 0..n {
        if i == 0 && stream == Stream.Assertion {
            continue
        }
        if (i & InterruptMask) == InterruptMask && runtime.TermPending(&*env) {
            return word.Term
        }
        if i != 0 {
            line.Push(Space) else { return runtime.InternalIn(env) }
        }
        v := runtime.Arg(&*env, fp, i)
        s := if stream != Stream.Print && word.IsSymbol(v) {
            symbol.DescriptiveString(env, v)
        } else {
            runtime.ToString(env, runtime.Arg(&*env, fp, i))
        }
        if word.IsSentinel(s) {
            return s
        }
        AppendString(env, mut line, s) else { return runtime.InternalIn(env) }
    }
    line.Push(LineFeed) else { return runtime.InternalIn(env) }
    if stream == Stream.Print || stream == Stream.Log {
        env.out.Extend(line.Items()) else { return runtime.InternalIn(env) }
    } else {
        env.jobs.console_errors.Extend(line.Items()) else { return runtime.InternalIn(env) }
    }
    return word.Undefined
}
