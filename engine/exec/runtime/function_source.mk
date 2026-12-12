// Why: Function.prototype.toString must preserve comments, exact whitespace
// and lone surrogates, including when a method is used as a property key.
// What: Source lookup for closures and isolated recompilation.
// How: The compiler maps each function index to one shared script. Read
// the verified image's source range without reparsing or invoking getters.

import oct_base.bits
import oct_front.lumen
import oct_front.prism
import oct_heap.word
import oct_object.cell
import oct_object.closure

/// Keep terminal controls and embedded line breaks in host labels out
/// of stack frames. Names are metadata, never input to module resolution.
export DisplaySourceName(name: str): str from name {
    bytes := name.AsBytes()
    for i in 0..bytes.Len() {
        if bytes[i] < 0x20 || bytes[i] == 0x7F || (bytes[i] >= 0x80 && prism.LineTerminatorLenAt(bytes, i) != 0) {
            return "<script>"
        }
    }
    return if bytes.Len() == 0 { "<script>" } else { name }
}

/// Save one named source for all compiled functions in a script. Keep
/// the exact bytes indexed by the parser. An eval string can start with
/// U+FEFF and can contain lone surrogates.
export JobQueue.RecordScriptSources(mut self, name: str, text: []u8, fns: []u32, bodies: []u32): OutOfMemory!void {
    if fns.Len() != bodies.Len() || fns.Len() == 0 {
        return
    }
    label := DisplaySourceName(name).AsBytes()
    start := self.source_bytes.Len()
    try self.source_bytes.Extend(text)
    self.source_bytes.Extend(label) else {
        self.source_bytes.Truncate(start)
        fail OutOfMemory
    }
    span_idx := self.script_spans.Len()
    self.script_spans.Push(ScriptSpan(start: start, len: text.Len(), name_len: label.Len())) else {
        self.source_bytes.Truncate(start)
        fail OutOfMemory
    }
    for i in 0..fns.Len() {
        try self.fn_bodies.Set(fns[i], FnBodyEntry(span_idx: span_idx, body_id: bodies[i]))
    }
}

/// Returns the name used at evaluation time, including on a cache hit.
export JobQueue.ScriptName(&self, fn_index: u32): ?str from self {
    entry := self.FnBodyEntryOf(fn_index) else { return none }
    spans := self.script_spans.Items()
    if entry.span_idx < 0 || entry.span_idx >= spans.Len() {
        return none
    }
    sp := spans[entry.span_idx]
    start := sp.start + sp.len
    all := self.source_bytes.Items()
    if start < 0 || start + sp.name_len > all.Len() {
        return none
    }
    label := str.From(all[start..(start + sp.name_len)]) else { return none }
    return some(label)
}

/// Looks up the script source slice and `body_id` for `fn_index`, if compiled via `ScriptEvaluation` (`A10`, `L6-08`).
export JobQueue.LookupFnBody(&self, fn_index: u32): ?(source: str, body_id: u32) from self {
    entry := self.FnBodyEntryOf(fn_index) else { return none }
    if entry.body_id == lumen.NoSourceBody {
        return none
    }
    data := self.ScriptBytes(&entry) else { return none }
    s := str.From(data) else { return none }
    return some((source: s, body_id: entry.body_id))
}

// Keep WTF-8 bytes intact. Dynamic JS source can contain lone surrogates.
JobQueue.ScriptBytes(&self, entry: &FnBodyEntry): ?[]u8 from self {
    spans := self.script_spans.Items()
    if entry.span_idx < 0 || entry.span_idx >= spans.Len() {
        return none
    }
    sp := spans[entry.span_idx]
    all := self.source_bytes.Items()
    if sp.start < 0 || sp.start + sp.len > all.Len() {
        return none
    }
    return some(all[sp.start..(sp.start + sp.len)])
}

/// Returns the `(span_idx, body_id)` entry for `fn_index` if registered (`L6-08`).
export JobQueue.FnBodyEntryOf(&self, fn_index: u32): ?FnBodyEntry {
    v := self.fn_bodies.Get(&fn_index) else { return none }
    return some(*v)
}

/// Registers an `(span_idx, body_id)` entry for `fn_index` (e.g. an isolated recompile, `L6-08`).
export JobQueue.RecordFnBodyEntry(mut self, fn_index: u32, entry: FnBodyEntry) {
    self.fn_bodies.Set(fn_index, entry) else {}
}

// ECMA-262 20.2.3.5 Function.prototype.toString (sec-function.prototype.tostring)
/// Return the original text for an ordinary script closure, or none if its
/// source is unavailable. Bound functions and proxies never forward this.
export FunctionSource(env: mut Env, func: word.Value): ?word.Value {
    if !word.IsObject(func) {
        return none
    }
    idx := word.RefIndex(func)
    kind := LookShape(&*env, idx).instance_type
    if !cell.IsFunctionType(kind) {
        return none
    }
    fi := env.s.bt.CellLoadRef32(env.s.c, idx, closure.OffCaptureCount, closure.OffFunctionIndex)
    entry := env.jobs.FnBodyEntryOf(fi) else { return none }
    img := env.code.States().Verified(fi) else { return none }
    header := img.Bytes()
    start := bits.ReadU32LE(header, lumen.ImageOffSourceStart) else { return none }
    len := bits.ReadU32LE(header, lumen.ImageOffSourceLen) else { return none }
    text := env.jobs.ScriptBytes(&entry) else { return none }
    end := int(start) + int(len)
    if len == 0 || end > text.Len() {
        return none
    }
    s := env.s.NewFlat(text[int(start)..end]) else {
        return some(InternalIn(env))
    }
    return some(word.EncodeStringUnchecked(s))
}
