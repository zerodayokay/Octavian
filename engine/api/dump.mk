// Why: the CLI --dump=bytecode mode needs human-readable disassembly without executing or publishing code.
// What: DumpFailed, DumpBytecode, and DumpBytecodeWithOptions.
// How: compiles JS/TS/TSX/ESM into an arena-backed DumpSink implementing lumen.RecordSink and formats each decoded function without touching a CodeTable.

import oct_exec.runtime
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.prism

/// What DumpBytecode fails with: the script does not parse or compile, or memory.
export error DumpFailed

// A sink that keeps each record, read back from its image as the engine reads it, numbered from 1.
view struct DumpSink {
    a: &Arena
    recs: List[lumen.CodeRecord]
}

impl lumen.RecordSink for DumpSink {
    Make(mut self, rec: &lumen.CodeRecord, body_id: u32): lumen.LumenError!u32 {
        img := try lumen.WriteImage(self.a, rec)
        try self.recs.Push(try lumen.ReadImage(self.a, img))
        return Trunc[u32](self.recs.Len())
    }
}

/// The bytecode of every function of `src` (named `name`, auto-detecting `.ts`, `.tsx`, `.mts`, `.cts`, `.mjs`),
/// children before the root body, each headed by its function number, as text in `a`.
export DumpBytecode(a: &Arena, name: str into a, src: str): (DumpFailed | OutOfMemory)!str from a {
    return try DumpBytecodeWithOptions(a, name, src, prism.ParseOptions.Default())
}

/// Like `DumpBytecode`, accepting explicit `prism.ParseOptions` (e.g. `experimental_structs`, JSX options).
export DumpBytecodeWithOptions(a: &Arena, name: str into a, src: str, opts: prism.ParseOptions): (DumpFailed | OutOfMemory)!str from a {
    sk := runtime.SourceKindForName(name)
    source := prism.Source.FromStr(a, name, src, sk.kind, sk.goal) else {
        fail DumpFailed
    }
    unit := prism.ParseSource(a, source, opts) else {
        fail DumpFailed
    }
    if unit.canonical_error.IsSome() {
        fail DumpFailed
    }
    var sink := DumpSink(a: a, recs: List[lumen.CodeRecord].New(a))
    _ = lumen.GenerateScript(a, &unit, mut sink) else {
        fail DumpFailed
    }
    var out := List[u8].New(a)
    for i in 0..sink.recs.Len() {
        text := verify.Disassemble(a, &sink.recs.Items()[i]) else {
            fail DumpFailed
        }
        head := try a.Fmt("function {n}:\n", (n: i + 1))
        try Append(mut out, head)
        try Append(mut out, text)
    }
    var buf := try a.Slice[u8](out.Len())
    for i in 0..out.Len() {
        buf[i] = out.Items()[i]
    }
    return str.From(buf[..]) else { fail DumpFailed }
}

// Appends `s`'s bytes to `out`.
// OCT: byte at a time until List gains an append of a slice.
Append(out: mut List[u8], s: str): OutOfMemory!void {
    for b in s.AsBytes() {
        try out.Push(b)
    }
}
