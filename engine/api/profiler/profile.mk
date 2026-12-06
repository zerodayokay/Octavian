// Why: CPU profilers need call-tree construction, PC-to-line resolution, and DevTools .cpuprofile / folded-stack serialization.
// What: CallFrameInfo, ProfileNode, Profile, CodeSymbolEntry, CodeSymbolTable, EscapeWtf8JsonBytes, LineTableCache, ResolveLumenFrameInfo*, ResolveJitFrameInfo*, ProfileBuilder, and Profile.{ToJsonStr, ToFoldedStr, WriteJson, WriteFoldedStacks}.
// How: caches prism.LineTable per script to resolve Lumen and JIT frames in O(log L) time and emits chunked JSON or folded stacks.

import oct_base.bits
import oct_exec.runtime
import oct_front.lumen
import oct_front.prism
import oct_heap.trusted
import oct_object.string

const ImageSecPositions: int = 9

/// Resolved call-frame metadata matching CDP `Runtime.CallFrame`.
export struct CallFrameInfo {
    /// Function name (or `"<script>"`, `"<anonymous>"`, `"<native>"`, `"(root)"`).
    export fn_name: str
    /// Script identifier string (`"0"` when synthetic, native).
    export script_id: str
    /// Source URL/path (`""` when synthetic, native).
    export url: str
    /// 1-based source line number (`0` when unknown).
    export line: u32
    /// 1-based source column number (`0` when unknown).
    export col: u32
    /// Function index in `CodeTable`, or `0xFFFF_FFFF` if none.
    export fn_index: u32
    /// Bytecode offset (Lumen) or machine-code offset (JIT).
    export pc: u32
    /// Installed code-object index for JIT frames, or `0`.
    export code_index: u32
    /// True for Mk native/builtin/runtime frames.
    export is_native: bool
}

/// One node in the `Profile` call-tree trie.
export view struct ProfileNode {
    /// 1-based node ID (`1` is always `"(root)"`).
    export id: u32
    /// Resolved frame identity and source position.
    export call_frame: CallFrameInfo
    /// Number of samples whose leaf landed directly on this node.
    export hit_count: u32
    /// Child node IDs.
    export children: List[u32]
}

/// Complete DevTools `Profile` built from collected samples.
export view struct Profile {
    /// Call-tree nodes starting with `id: 1` (`"(root)"`).
    export nodes: List[ProfileNode]
    /// Profile start timestamp in microseconds.
    export start_time_us: u64
    /// Profile end timestamp in microseconds.
    export end_time_us: u64
    /// Sequence of sampled leaf node IDs.
    export samples: List[u32]
    /// Microsecond time deltas parallel to `samples`.
    export time_deltas: List[u64]
}

/// Symbol table entry mapping an installed JIT `code_index` or Lumen `fn_index` to its source metadata.
export struct CodeSymbolEntry {
    export code_index: u32
    export fn_index: u32
    export name: str
    export url: str
    export line: u32
    export col: u32
}

struct FnUrlEntry {
    fn_index: u32
    url: str
}

/// Side symbol registry mapping `code_index` -> JIT symbol info and `fn_index` -> script URL.
export view struct CodeSymbolTable {
    a: &Arena
    code_syms: Map[u32, CodeSymbolEntry]
    fn_urls: Map[u32, str]
    default_url: str
}

/// Creates an empty `CodeSymbolTable` backed by `a`.
export CodeSymbolTable.New(a: &Arena): CodeSymbolTable from a {
    return CodeSymbolTable(
        a: a,
        code_syms: Map[u32, CodeSymbolEntry].New(a),
        fn_urls: Map[u32, str].New(a),
        default_url: "<script>",
    )
}

/// Sets the fallback URL used when a `ScriptEvaluation` function has no explicit URL override.
export CodeSymbolTable.SetDefaultUrl(mut self, url: str) *self into self {
    self.default_url = DupProfileStr(self.a, url) else { "<script>" }
}

/// Associates script URL `url` with `fn_index`.
export CodeSymbolTable.RegisterFnUrl(mut self, fn_index: u32, url: str): OutOfMemory!void {
    kept := try DupProfileStr(self.a, url)
    try self.fn_urls.Set(fn_index, kept)
}

/// Associates compiled functions `[from_fn..to_fn)` (inclusive) or a slice of `fn_index`es with `url`.
export CodeSymbolTable.RegisterFnListUrl(mut self, fn_indices: []u32, url: str): OutOfMemory!void {
    kept := try DupProfileStr(self.a, url)
    for fi in fn_indices {
        try self.fn_urls.Set(fi, kept)
    }
}

/// Registers JIT code object `code_index` with its originating `fn_index`, name, and source position.
export CodeSymbolTable.RegisterCodeSymbol(
    mut self,
    code_index: u32,
    fn_index: u32,
    name: str,
    url: str,
    line: u32,
    col: u32,
): OutOfMemory!void {
    n_copy := try DupProfileStr(self.a, name)
    u_copy := try DupProfileStr(self.a, url)
    try self.code_syms.Set(code_index, CodeSymbolEntry(
        code_index: code_index,
        fn_index: fn_index,
        name: n_copy,
        url: u_copy,
        line: line,
        col: col,
    ))
}

/// Looks up a registered JIT symbol by `code_index`.
export CodeSymbolTable.LookupCode(&self, code_index: u32): ?CodeSymbolEntry {
    if e := self.code_syms.Get(&code_index) {
        return some(*e)
    }
    return none
}

/// Looks up the URL for `fn_index`, falling back to `default_url`.
export CodeSymbolTable.UrlOf(&self, fn_index: u32): str from self {
    if u := self.fn_urls.Get(&fn_index) {
        return *u
    }
    return self.default_url
}

DupProfileStr(a: &Arena, s: str): OutOfMemory!str from a {
    bs := s.AsBytes()
    var buf := try a.Slice[u8](bs.Len())
    buf.CopyFrom(bs)
    return str.From(buf[..]) else { "" }
}

PushHex4Lower(out: mut List[u8], v: u32): OutOfMemory!void {
    hex := b"0123456789abcdef"
    try out.Push(hex[Cast[int]((v >> 12) & 0x0F)])
    try out.Push(hex[Cast[int]((v >> 8) & 0x0F)])
    try out.Push(hex[Cast[int]((v >> 4) & 0x0F)])
    try out.Push(hex[Cast[int](v & 0x0F)])
}

/// Escapes raw WTF-8 (or arbitrary) bytes into RFC 8259 JSON string body bytes (without surrounding quotes).
/// - Escapes `"`, `\`, `\b`, `\f`, `\n`, `\r`, `\t`, and ASCII control chars `< 0x20` as `\u00xx`.
/// - Encodes WTF-8 lone surrogates (`0xED 0xA0..0xBF 0x80..0xBF`, U+D800..U+DFFF) losslessly as `\udxxx`.
/// - Preserves valid UTF-8 scalar sequences (2, 3, and 4-byte) verbatim.
/// - Replaces any malformed/truncated byte with `\ufffd`.
/// Output is always valid UTF-8 and valid RFC 8259 JSON string content.
export EscapeWtf8JsonBytes(bytes: []u8, out: mut List[u8]): OutOfMemory!void {
    n := bytes.Len()
    var i := 0
    for i < n {
        b0 := bytes[i]
        if b0 < 0x80 {
            if b0 == 0x22 {
                try out.Push(0x5C)
                try out.Push(0x22)
            } else if b0 == 0x5C {
                try out.Push(0x5C)
                try out.Push(0x5C)
            } else if b0 == 0x08 {
                try out.Push(0x5C)
                try out.Push(0x62)
            } else if b0 == 0x0C {
                try out.Push(0x5C)
                try out.Push(0x66)
            } else if b0 == 0x0A {
                try out.Push(0x5C)
                try out.Push(0x6E)
            } else if b0 == 0x0D {
                try out.Push(0x5C)
                try out.Push(0x72)
            } else if b0 == 0x09 {
                try out.Push(0x5C)
                try out.Push(0x74)
            } else if b0 < 0x20 {
                try out.Push(0x5C)
                try out.Push(0x75)
                try PushHex4Lower(out, u32(b0))
            } else {
                try out.Push(b0)
            }
            i += 1
        } else if b0 >= 0xC2 && b0 <= 0xDF {
            if i + 1 < n && (bytes[i + 1] & 0xC0) == 0x80 {
                try out.Push(b0)
                try out.Push(bytes[i + 1])
                i += 2
            } else {
                try PushAsciiBytes(out, "\\ufffd")
                i += 1
            }
        } else if b0 >= 0xE0 && b0 <= 0xEF {
            if i + 2 < n && (bytes[i + 1] & 0xC0) == 0x80 && (bytes[i + 2] & 0xC0) == 0x80 {
                b1 := bytes[i + 1]
                b2 := bytes[i + 2]
                cp := ((u32(b0) & 0x0F) << 12) | ((u32(b1) & 0x3F) << 6) | (u32(b2) & 0x3F)
                if cp >= 0xD800 && cp <= 0xDFFF {
                    // WTF-8 lone surrogate -> valid JSON \udxxx escape.
                    try out.Push(0x5C)
                    try out.Push(0x75)
                    try PushHex4Lower(out, cp)
                    i += 3
                } else if cp >= 0x0800 {
                    try out.Push(b0)
                    try out.Push(b1)
                    try out.Push(b2)
                    i += 3
                } else {
                    try PushAsciiBytes(out, "\\ufffd")
                    i += 1
                }
            } else {
                try PushAsciiBytes(out, "\\ufffd")
                i += 1
            }
        } else if b0 >= 0xF0 && b0 <= 0xF4 {
            if i + 3 < n && (bytes[i + 1] & 0xC0) == 0x80 && (bytes[i + 2] & 0xC0) == 0x80 && (bytes[i + 3] & 0xC0) == 0x80 {
                b1 := bytes[i + 1]
                b2 := bytes[i + 2]
                b3 := bytes[i + 3]
                cp := ((u32(b0) & 0x07) << 18) | ((u32(b1) & 0x3F) << 12) | ((u32(b2) & 0x3F) << 6) | (u32(b3) & 0x3F)
                if cp >= 0x1_0000 && cp <= 0x10_FFFF {
                    try out.Push(b0)
                    try out.Push(b1)
                    try out.Push(b2)
                    try out.Push(b3)
                    i += 4
                } else {
                    try PushAsciiBytes(out, "\\ufffd")
                    i += 1
                }
            } else {
                try PushAsciiBytes(out, "\\ufffd")
                i += 1
            }
        } else {
            try PushAsciiBytes(out, "\\ufffd")
            i += 1
        }
    }
}

/// Converts raw WTF-8 bytes into a valid UTF-8 string for profile/symbol text by replacing lone surrogates and
/// invalid sequences with `\uXXXX` / `\ufffd` escapes.
FormatWtf8DisplayStr(a: &Arena, bytes: []u8): OutOfMemory!str from a {
    match str.From(bytes) {
        ok(s) { return try DupProfileStr(a, s) }
        err(_) {}
    }
    var out := List[u8].New(a)
    n := bytes.Len()
    var i := 0
    for i < n {
        b0 := bytes[i]
        if b0 < 0x80 {
            try out.Push(b0)
            i += 1
        } else if b0 >= 0xC2 && b0 <= 0xDF && i + 1 < n && (bytes[i + 1] & 0xC0) == 0x80 {
            try out.Push(b0)
            try out.Push(bytes[i + 1])
            i += 2
        } else if b0 >= 0xE0 && b0 <= 0xEF && i + 2 < n && (bytes[i + 1] & 0xC0) == 0x80 && (bytes[i + 2] & 0xC0) == 0x80 {
            b1 := bytes[i + 1]
            b2 := bytes[i + 2]
            cp := ((u32(b0) & 0x0F) << 12) | ((u32(b1) & 0x3F) << 6) | (u32(b2) & 0x3F)
            if cp >= 0xD800 && cp <= 0xDFFF {
                try out.Push(0x5C)
                try out.Push(0x75)
                try PushHex4Lower(mut out, cp)
                i += 3
            } else if cp >= 0x0800 {
                try out.Push(b0)
                try out.Push(b1)
                try out.Push(b2)
                i += 3
            } else {
                try PushAsciiBytes(mut out, "\\ufffd")
                i += 1
            }
        } else if b0 >= 0xF0 && b0 <= 0xF4 && i + 3 < n && (bytes[i + 1] & 0xC0) == 0x80 && (bytes[i + 2] & 0xC0) == 0x80 && (bytes[i + 3] & 0xC0) == 0x80 {
            b1 := bytes[i + 1]
            b2 := bytes[i + 2]
            b3 := bytes[i + 3]
            cp := ((u32(b0) & 0x07) << 18) | ((u32(b1) & 0x3F) << 12) | ((u32(b2) & 0x3F) << 6) | (u32(b3) & 0x3F)
            if cp >= 0x1_0000 && cp <= 0x10_FFFF {
                try out.Push(b0)
                try out.Push(b1)
                try out.Push(b2)
                try out.Push(b3)
                i += 4
            } else {
                try PushAsciiBytes(mut out, "\\ufffd")
                i += 1
            }
        } else {
            try PushAsciiBytes(mut out, "\\ufffd")
            i += 1
        }
    }
    var buf := try a.Slice[u8](out.Len())
    buf.CopyFrom(out.Items())
    return str.From(buf[..]) else { "" }
}

ReadAtomBytes(a: &Arena, cells: &string.Cells, atom_id: u32): OutOfMemory!?[]u8 from a {
    if atom_id == 0 || atom_id == lumen.ImageNoAtom {
        return none
    }
    span := cells.SpanOf(atom_id) else {
        return none
    }
    if span.len == 0 {
        return none
    }
    n := Cast[int](span.len)
    var buf := try a.Slice[u8](n)
    cells.ReadBytes(span.idx, span.size, span.off, mut buf[..])
    return some(buf[..])
}

ReadAtomText(a: &Arena, cells: &string.Cells, atom_id: u32): OutOfMemory!?str from a {
    bs := try ReadAtomBytes(a, cells, atom_id) else {
        return none
    }
    return some(try FormatWtf8DisplayStr(a, bs))
}

/// Per-script `prism.LineTable` cache eliminating repeated `O(S)` source scans per sample during profile
/// resolution. Keyed by `JobQueue.FnBodyEntryOf(fn_index).span_idx` so all functions in the same script share one
/// precomputed `LineTable` and resolve `(line, col)` in `O(log L)`.
export view struct LineTableCache {
    a: &Arena
    by_span: Map[int, prism.LineTable]
    by_fn: Map[u32, prism.LineTable]
    builds: u64
    hits: u64
}

/// Creates an empty `LineTableCache` backed by `a`.
export LineTableCache.New(a: &Arena): LineTableCache from a {
    return LineTableCache(
        a: a,
        by_span: Map[int, prism.LineTable].New(a),
        by_fn: Map[u32, prism.LineTable].New(a),
        builds: 0,
        hits: 0,
    )
}

/// Number of `prism.LineTable.FromBytes` builds performed (one per distinct script span).
export LineTableCache.Builds(&self): u64 {
    return self.builds
}

/// Number of cached `LineTable` hits.
export LineTableCache.Hits(&self): u64 {
    return self.hits
}

/// Resolves 1-based `(line, col)` for `src_off` in `fn_index`'s script source using cached `prism.LineTable` (`O(log L)`).
export LineTableCache.Lookup(
    mut self,
    jobs: &runtime.JobQueue,
    fn_index: u32,
    src_off: u32,
): OutOfMemory!?prism.LineCol {
    body := jobs.LookupFnBody(fn_index) else {
        return none
    }
    src_bytes := body.source.AsBytes()
    if entry := jobs.FnBodyEntryOf(fn_index) {
        span_idx := entry.span_idx
        if existing := self.by_span.Get(&span_idx) {
            self.hits = self.hits +% 1
            return some(existing.Lookup(src_bytes, src_off))
        }
        lt := try prism.LineTable.FromBytes(self.a, src_bytes)
        lc := lt.Lookup(src_bytes, src_off)
        try self.by_span.Set(span_idx, lt)
        self.builds = self.builds +% 1
        return some(lc)
    }
    if existing := self.by_fn.Get(&fn_index) {
        self.hits = self.hits +% 1
        return some(existing.Lookup(src_bytes, src_off))
    }
    lt := try prism.LineTable.FromBytes(self.a, src_bytes)
    lc := lt.Lookup(src_bytes, src_off)
    try self.by_fn.Set(fn_index, lt)
    self.builds = self.builds +% 1
    return some(lc)
}

LookupLumenSourceOffset(img_bytes: []u8, pc: u32): ?u32 {
    pos_off := bits.ReadU32LE(img_bytes, lumen.ImageDirOffset + 8 * ImageSecPositions) else {
        return none
    }
    pos_len := bits.ReadU32LE(img_bytes, lumen.ImageDirOffset + 8 * ImageSecPositions + 4) else {
        return none
    }
    end_u64 := u64(pos_off) +% u64(pos_len)
    if end_u64 > Cast[u64](img_bytes.Len()) || pos_len == 0 {
        return none
    }
    sec := img_bytes[Cast[int](pos_off)..Cast[int](end_u64)]
    hit := (lumen.LookupSourcePosEncoded(sec, pc) else { none }) else {
        return none
    }
    return some(hit.source_pos)
}

DefaultFnKindName(kind: lumen.FunctionKind): str {
    return match kind {
        .Script { "<script>" }
        .Eval { "<eval>" }
        .Module { "<module>" }
        _ { "<anonymous>" }
    }
}

/// Resolves a Lumen `(fn_index, pc)` frame using a reusable `LineTableCache` (`O(log L)` per sample).
export ResolveLumenFrameInfoCached(
    a: &Arena,
    code: ?&trusted.CodeTable,
    cells: ?&string.Cells,
    jobs: ?&runtime.JobQueue,
    symbols: ?&CodeSymbolTable,
    lt_cache: mut LineTableCache,
    fn_index: u32,
    pc: u32,
): OutOfMemory!CallFrameInfo from a {
    url := if syms := symbols { try DupProfileStr(a, syms.UrlOf(fn_index)) } else { "<script>" }
    script_id := try a.Fmt("{n}", (n: fn_index))
    var fn_name := "<anonymous>"
    var line: u32 = 0
    var col: u32 = 0
    var is_native := false

    if ct := code {
        if entry := ct.GetFunction(fn_index) {
            if entry.Kind() == trusted.CodeKindNative {
                is_native = true
                fn_name = "<native>"
            } else if img := ct.States().Verified(fn_index) {
                bytes := img.Bytes()
                if info := lumen.ImageFunction(bytes) {
                    var resolved := false
                    if cl := cells {
                        if nm := try ReadAtomText(a, cl, info.name_atom) {
                            fn_name = nm
                            resolved = true
                        }
                    }
                    if !resolved {
                        fn_name = DefaultFnKindName(info.kind)
                    }
                    if pc != runtime.NoPc {
                        if src_off := LookupLumenSourceOffset(bytes, pc) {
                            if jq := jobs {
                                if lc := try lt_cache.Lookup(jq, fn_index, src_off) {
                                    line = lc.line
                                    col = lc.col
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    return CallFrameInfo(
        fn_name: fn_name,
        script_id: script_id,
        url: if is_native { "" } else { url },
        line: line,
        col: col,
        fn_index: fn_index,
        pc: pc,
        code_index: 0,
        is_native: is_native,
    )
}

/// Resolves a Lumen `(fn_index, pc)` frame to function name and source position.
export ResolveLumenFrameInfo(
    a: &Arena,
    code: ?&trusted.CodeTable,
    cells: ?&string.Cells,
    jobs: ?&runtime.JobQueue,
    symbols: ?&CodeSymbolTable,
    fn_index: u32,
    pc: u32,
): OutOfMemory!CallFrameInfo from a {
    var lt_cache := LineTableCache.New(a)
    return try ResolveLumenFrameInfoCached(a, code, cells, jobs, symbols, mut lt_cache, fn_index, pc)
}

/// Resolves a generated JIT `(code_index, pc_off)` frame using a reusable `LineTableCache`.
export ResolveJitFrameInfoCached(
    a: &Arena,
    code: ?&trusted.CodeTable,
    cells: ?&string.Cells,
    jobs: ?&runtime.JobQueue,
    symbols: ?&CodeSymbolTable,
    lt_cache: mut LineTableCache,
    code_index: u32,
    pc_off: u32,
): OutOfMemory!CallFrameInfo from a {
    if syms := symbols {
        if hit := syms.LookupCode(code_index) {
            var fn_name := try DupProfileStr(a, hit.name)
            var url := try DupProfileStr(a, hit.url)
            var line := hit.line
            var col := hit.col
            if hit.fn_index != 0 && hit.fn_index != 0xFFFF_FFFF && (fn_name.Len() == 0 || line == 0) {
                lumen_info := try ResolveLumenFrameInfoCached(a, code, cells, jobs, symbols, lt_cache, hit.fn_index, 0)
                if fn_name.Len() == 0 {
                    fn_name = lumen_info.fn_name
                }
                if url.Len() == 0 {
                    url = lumen_info.url
                }
                if line == 0 {
                    line = lumen_info.line
                    col = lumen_info.col
                }
            }
            sid := try a.Fmt("jit:{c}", (c: code_index))
            return CallFrameInfo(
                fn_name: if fn_name.Len() > 0 { fn_name } else { try a.Fmt("oct:jit#code_{c}", (c: code_index)) },
                script_id: sid,
                url: url,
                line: line,
                col: col,
                fn_index: hit.fn_index,
                pc: pc_off,
                code_index: code_index,
                is_native: false,
            )
        }
    }
    var prefix := "oct:jit#"
    if ct := code {
        if obj := ct.GetCodeObject(code_index) {
            prefix = match obj.Kind() {
                trusted.CodeKindGlintFn { "oct:glint#" }
                trusted.CodeKindHeliosFn { "oct:helios#" }
                trusted.CodeKindHeliosOsr { "oct:helios_osr#" }
                trusted.CodeKindRegex { "oct:regex#" }
                trusted.CodeKindEntryStub { "oct:jit:EntryRoute#" }
                trusted.CodeKindSharedStubs { "oct:jit:EnterRay#" }
                _ { "oct:jit#" }
            }
        }
    }
    name := try a.Fmt("{p}code_{c}", (p: prefix, c: code_index))
    sid := try a.Fmt("jit:{c}", (c: code_index))
    return CallFrameInfo(
        fn_name: name,
        script_id: sid,
        url: "",
        line: 0,
        col: 0,
        fn_index: 0xFFFF_FFFF,
        pc: pc_off,
        code_index: code_index,
        is_native: false,
    )
}

/// Resolves a generated JIT `(code_index, pc_off)` frame via `CodeSymbolTable` / `CodeTable`.
export ResolveJitFrameInfo(
    a: &Arena,
    code: ?&trusted.CodeTable,
    cells: ?&string.Cells,
    jobs: ?&runtime.JobQueue,
    symbols: ?&CodeSymbolTable,
    code_index: u32,
    pc_off: u32,
): OutOfMemory!CallFrameInfo from a {
    var lt_cache := LineTableCache.New(a)
    return try ResolveJitFrameInfoCached(a, code, cells, jobs, symbols, mut lt_cache, code_index, pc_off)
}

FrameKeysEqual(a: &CallFrameInfo, b: &CallFrameInfo): bool {
    return a.fn_name == b.fn_name &&
        a.url == b.url &&
        a.line == b.line &&
        a.col == b.col &&
        a.is_native == b.is_native
}

/// Incremental DevTools `Profile` trie builder.
export view struct ProfileBuilder {
    a: &Arena
    nodes: List[ProfileNode]
    samples: List[u32]
    time_deltas: List[u64]
    start_time_us: u64
    last_time_us: u64
    end_time_us: u64
}

/// Creates a new `ProfileBuilder` initialized with root node `1` (`"(root)"`).
export ProfileBuilder.New(a: &Arena, start_time_us: u64): OutOfMemory!ProfileBuilder from a {
    var nodes := List[ProfileNode].New(a)
    root_cf := CallFrameInfo(
        fn_name: "(root)",
        script_id: "0",
        url: "",
        line: 0,
        col: 0,
        fn_index: 0xFFFF_FFFF,
        pc: 0,
        code_index: 0,
        is_native: false,
    )
    try nodes.Push(ProfileNode(
        id: 1,
        call_frame: root_cf,
        hit_count: 0,
        children: List[u32].New(a),
    ))
    return ProfileBuilder(
        a: a,
        nodes: nodes,
        samples: List[u32].New(a),
        time_deltas: List[u64].New(a),
        start_time_us: start_time_us,
        last_time_us: start_time_us,
        end_time_us: start_time_us,
    )
}

/// Inserts one sample with frames ordered innermost-first (`frames[0]` = leaf, `frames[len - 1]` = outermost).
export ProfileBuilder.AddSample(mut self, timestamp_us: u64, frames: []CallFrameInfo): OutOfMemory!void *frames into self {
    var cur_idx := 0
    var i := frames.Len()
    for i > 0 {
        i -= 1
        cf := frames[i]
        var found_idx := -1
        children := self.nodes.Items()[cur_idx].children.Items()
        for child_id in children {
            c_idx := Cast[int](child_id -% 1)
            if c_idx >= 0 && c_idx < self.nodes.Len() {
                if FrameKeysEqual(&self.nodes.Items()[c_idx].call_frame, &cf) {
                    found_idx = c_idx
                    break
                }
            }
        }
        if found_idx >= 0 {
            cur_idx = found_idx
        } else {
            new_id := Trunc[u32](Cast[u64](self.nodes.Len() + 1))
            try self.nodes.Push(ProfileNode(
                id: new_id,
                call_frame: cf,
                hit_count: 0,
                children: List[u32].New(self.a),
            ))
            try self.nodes.ItemsMut()[cur_idx].children.Push(new_id)
            cur_idx = Cast[int](new_id -% 1)
        }
    }
    self.nodes.ItemsMut()[cur_idx].hit_count = self.nodes.Items()[cur_idx].hit_count +% 1
    leaf_id := self.nodes.Items()[cur_idx].id
    try self.samples.Push(leaf_id)
    delta := if timestamp_us >= self.last_time_us { timestamp_us -% self.last_time_us } else { u64(0) }
    try self.time_deltas.Push(delta)
    if timestamp_us > self.last_time_us {
        self.last_time_us = timestamp_us
    }
    if timestamp_us > self.end_time_us {
        self.end_time_us = timestamp_us
    }
}

/// Finalizes the `Profile` with `end_time_us`.
export ProfileBuilder.Finish(self, end_time_us: u64): Profile from self {
    ProfileBuilder(a: _, nodes, samples, time_deltas, start_time_us, last_time_us: _, end_time_us: b_end) := self
    end_us := if end_time_us >= b_end { end_time_us } else { b_end }
    return Profile(
        nodes: nodes,
        start_time_us: start_time_us,
        end_time_us: end_us,
        samples: samples,
        time_deltas: time_deltas,
    )
}

PushJsonEscaped(out: mut List[u8], s: str): OutOfMemory!void {
    try out.Push(0x22)
    try EscapeWtf8JsonBytes(s.AsBytes(), out)
    try out.Push(0x22)
}

PushAsciiBytes(out: mut List[u8], s: str): OutOfMemory!void {
    for b in s.AsBytes() {
        try out.Push(b)
    }
}

PushU64Dec(out: mut List[u8], v: u64): OutOfMemory!void {
    var tmp: [24]u8 = [0; 24]
    var k := 24
    var x := v
    for {
        k -= 1
        tmp[k] = 0x30 + Trunc[u8](x % 10)
        x = x / 10
        if x == 0 {
            break
        }
    }
    for i in k..24 {
        try out.Push(tmp[i])
    }
}

PushI32Dec(out: mut List[u8], v: i32): OutOfMemory!void {
    if v < 0 {
        try out.Push(0x2D)
        try PushU64Dec(out, Cast[u64](-i64(v)))
        return
    }
    try PushU64Dec(out, Cast[u64](v))
}

/// Serializes `self` as Chrome DevTools `.cpuprofile` JSON.
export Profile.ToJsonStr(&self, a: &Arena): OutOfMemory!str from a {
    var out := List[u8].New(a)
    try PushAsciiBytes(mut out, "{\"nodes\":[")
    nodes := self.nodes.Items()
    for i in 0..nodes.Len() {
        if i > 0 {
            try out.Push(0x2C)
        }
        nd := &nodes[i]
        ln: i32 = if nd.call_frame.line > 0 { Trunc[i32](nd.call_frame.line -% 1) } else { -1 }
        cl: i32 = if nd.call_frame.col > 0 { Trunc[i32](nd.call_frame.col -% 1) } else { -1 }
        try PushAsciiBytes(mut out, "{\"id\":")
        try PushU64Dec(mut out, u64(nd.id))
        try PushAsciiBytes(mut out, ",\"callFrame\":{\"functionName\":")
        try PushJsonEscaped(mut out, nd.call_frame.fn_name)
        try PushAsciiBytes(mut out, ",\"scriptId\":")
        try PushJsonEscaped(mut out, nd.call_frame.script_id)
        try PushAsciiBytes(mut out, ",\"url\":")
        try PushJsonEscaped(mut out, nd.call_frame.url)
        try PushAsciiBytes(mut out, ",\"lineNumber\":")
        try PushI32Dec(mut out, ln)
        try PushAsciiBytes(mut out, ",\"columnNumber\":")
        try PushI32Dec(mut out, cl)
        try PushAsciiBytes(mut out, "},\"hitCount\":")
        try PushU64Dec(mut out, u64(nd.hit_count))
        try PushAsciiBytes(mut out, ",\"children\":[")
        ch := nd.children.Items()
        for ci in 0..ch.Len() {
            if ci > 0 {
                try out.Push(0x2C)
            }
            try PushU64Dec(mut out, u64(ch[ci]))
        }
        try PushAsciiBytes(mut out, "]}")
    }
    try PushAsciiBytes(mut out, "],\"startTime\":")
    try PushU64Dec(mut out, self.start_time_us)
    try PushAsciiBytes(mut out, ",\"endTime\":")
    try PushU64Dec(mut out, self.end_time_us)
    try PushAsciiBytes(mut out, ",\"samples\":[")
    sm := self.samples.Items()
    for si in 0..sm.Len() {
        if si > 0 {
            try out.Push(0x2C)
        }
        try PushU64Dec(mut out, u64(sm[si]))
    }
    try PushAsciiBytes(mut out, "],\"timeDeltas\":[")
    td := self.time_deltas.Items()
    for ti in 0..td.Len() {
        if ti > 0 {
            try out.Push(0x2C)
        }
        try PushU64Dec(mut out, td[ti])
    }
    try PushAsciiBytes(mut out, "]}")
    var buf := try a.Slice[u8](out.Len())
    buf.CopyFrom(out.Items())
    return str.From(buf[..]) else { "" }
}

/// Formats `self` into folded-stack text (frame0, frame1... count\n) named by source position.
export Profile.ToFoldedStr(&self, a: &Arena): OutOfMemory!str from a {
    nodes := self.nodes.Items()
    if nodes.Len() == 0 {
        return ""
    }
    var parent := try a.Slice[int](nodes.Len())
    for i in 0..nodes.Len() {
        parent[i] = -1
    }
    for i in 0..nodes.Len() {
        for child_id in nodes[i].children.Items() {
            c_idx := Cast[int](child_id -% 1)
            if c_idx >= 0 && c_idx < nodes.Len() {
                parent[c_idx] = i
            }
        }
    }
    var lines := List[u8].New(a)
    for i in 0..nodes.Len() {
        hc := nodes[i].hit_count
        if hc == 0 {
            continue
        }
        var chain := List[int].New(a)
        var cur := i
        var steps := 0
        for cur >= 0 && cur < nodes.Len() && steps < 512 {
            try chain.Push(cur)
            p := parent[cur]
            if p == cur {
                break
            }
            cur = p
            steps += 1
        }
        var wrote_any := false
        var ci := chain.Len()
        for ci > 0 {
            ci -= 1
            nd := &nodes[chain.Items()[ci]]
            // Skip synthetic (root) unless it is the only node hit.
            if nd.id == 1 && chain.Len() > 1 {
                continue
            }
            if wrote_any {
                try lines.Push(0x3B)
            }
            wrote_any = true
            try PushAsciiBytes(mut lines, nd.call_frame.fn_name)
            if nd.call_frame.line > 0 {
                u := if nd.call_frame.url.Len() > 0 { nd.call_frame.url } else { "<script>" }
                try PushAsciiBytes(mut lines, " (")
                try PushAsciiBytes(mut lines, u)
                try lines.Push(0x3A)
                try PushU64Dec(mut lines, u64(nd.call_frame.line))
                try lines.Push(0x3A)
                try PushU64Dec(mut lines, u64(nd.call_frame.col))
                try lines.Push(0x29)
            }
        }
        if !wrote_any {
            try PushAsciiBytes(mut lines, "(root)")
        }
        try lines.Push(0x20)
        try PushU64Dec(mut lines, u64(hc))
        try lines.Push(0x0A)
    }
    var buf := try a.Slice[u8](lines.Len())
    buf.CopyFrom(lines.Items())
    return str.From(buf[..]) else { "" }
}

/// Streams `Profile` JSON in chunks of `chunk_bytes` to `writer`.
export Profile.WriteJson[W: SnapshotWriter](&self, a: &Arena, chunk_bytes: int, writer: mut W): SnapshotError!void {
    text := try self.ToJsonStr(a)
    try WriteStrChunked(text, chunk_bytes, mut *writer)
}

/// Streams folded-stack lines in chunks of `chunk_bytes` to `writer`.
export Profile.WriteFoldedStacks[W: SnapshotWriter](&self, a: &Arena, chunk_bytes: int, writer: mut W): SnapshotError!void {
    text := try self.ToFoldedStr(a)
    try WriteStrChunked(text, chunk_bytes, mut *writer)
}

WriteStrChunked[W: SnapshotWriter](s: str, chunk_bytes: int, writer: mut W): SnapshotError!void {
    bs := s.AsBytes()
    step := if chunk_bytes <= 0 { 4096 } else { chunk_bytes }
    var off := 0
    for off < bs.Len() {
        rem := bs.Len() - off
        take := if rem < step { rem } else { step }
        if !writer.WriteChunk(bs[off..(off + take)]) {
            fail WriteFailed
        }
        off += take
    }
}
