// Why: Disassembly must use the same source goal and syntax flags as execution.
// What: DumpBytecode and Inside.DumpBytecode for a live host.
// How: Print each Lumen record directly into the caller's text buffer,
// children first, without allocating an image or publishing any functions.

import oct_exec.runtime
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.prism

/// Source parsing, compilation or bytecode decoding failed.
export error DumpFailed

view struct DumpSink {
    a: &Arena
    out: Text
    count: u32
}

impl lumen.RecordSink for DumpSink {
    Make(mut self, rec: &lumen.CodeRecord, body_id: u32): lumen.LumenError!u32 {
        _ = body_id
        var sc := try self.a.Sub()
        defer sc.Free()
        text := verify.Disassemble(&sc, rec) else { fail lumen.BadRecordHeader }
        self.count += 1
        head := try sc.Fmt("function {n}:\n", (n: self.count))
        try self.out.Push(head)
        try self.out.Push(text)
        return self.count
    }
}

/// Disassemble with this agent's configuration, including JSX and proposal flags.
export Inside.DumpBytecode(&self, a: &Arena, name: str, src: str, as_module: bool): (DumpFailed | OutOfMemory)!str from a {
    opts := try runtime.ScriptParseOptionsIn(a, &self.env)
    return try DumpBytecode(a, name, src, as_module, opts)
}

/// Disassemble with explicit parser options. Set as_module to force a module
/// for an inline expression or a file with an ordinary script extension.
export DumpBytecode(
    a: &Arena,
    name: str,
    src: str,
    as_module: bool,
    opts: prism.ParseOptions,
): (DumpFailed | OutOfMemory)!str from a {
    var sc := try a.Sub()
    defer sc.Free()
    sk := runtime.SourceKindForName(name)
    goal := if as_module { prism.ParseGoal.ModuleGoal } else { sk.goal }
    kind := if as_module { runtime.ModuleSourceKind(sk.kind) } else { sk.kind }
    kept := try sc.Dup(name)
    source := prism.Source.FromStr(&sc, kept, src, kind, goal) else { fail DumpFailed }
    unit := prism.ParseSource(&sc, source, opts) else { fail DumpFailed }
    if unit.canonical_error.IsSome() { fail DumpFailed }
    var sink := DumpSink(a: a, out: Text.New(a), count: 0)
    _ = lumen.GenerateScript(&sc, &unit, mut sink) else { fail DumpFailed }
    DumpSink(a: _, out, count: _) := sink
    return out.Done()
}
