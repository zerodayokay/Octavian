// Why: Function.prototype.toString must preserve comments, exact whitespace
// and lone surrogates, including when a method is used as a property key.
// What: Source lookup for closures and isolated recompilation.
// How: The compiler maps each function index to one shared script. Read
// the verified image's source range without reparsing or invoking getters.

import oct_base.bits
import oct_front.lumen
import oct_heap.word
import oct_object.cell
import oct_object.closure

/// Records script source bytes and maps each compiled function index to `(span_idx, body_id)` (`A10`, `L6-08`).
export JobQueue.RecordScriptSources(mut self, text: str, fns: []u32, bodies: []u32) {
    self.RecordScriptBytes(text.AsBytes(), fns, bodies)
}

// Dynamic sources are already canonical WTF-8. Preserve those exact bytes
// for function source ranges, and use a single bulk append per script.
JobQueue.RecordScriptBytes(mut self, tb: []u8, fns: []u32, bodies: []u32) {
    if fns.Len() != bodies.Len() || fns.Len() == 0 {
        return
    }
    start := self.source_bytes.Len()
    self.source_bytes.Extend(tb) else { return }
    span_idx := self.script_spans.Len()
    self.script_spans.Push(ScriptSpan(start: start, len: tb.Len())) else {
        self.source_bytes.Truncate(start)
        return
    }
    for i in 0..fns.Len() {
        self.fn_bodies.Set(fns[i], FnBodyEntry(span_idx: span_idx, body_id: bodies[i])) else {}
    }
}

/// Looks up the script source slice and `body_id` for `fn_index`, if compiled via `ScriptEvaluation` (`A10`, `L6-08`).
export JobQueue.LookupFnBody(&self, fn_index: u32): ?(source: str, body_id: u32) from self {
    entry := self.FnBodyEntryOf(fn_index) else { return none }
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
    // A constructor body covers only the constructor method, not the class.
    if !cell.IsFunctionType(kind) || kind == cell.InstanceClassConstructor {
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
