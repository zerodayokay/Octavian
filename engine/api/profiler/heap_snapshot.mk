// Why: heap profilers need a single-pass O(N + E) .heapsnapshot JSON stream with string escaping and key redaction.
// What: SnapshotOptions, HeapSnapshotSummary, SnapshotEnvMeta, StreamHeapSnapshot, StreamHeapSnapshotWithIds, and StreamEnvHeapSnapshot.
// How: runs walk.HeapWalkWithIds once, appends edges to per-node singly-linked lists, escapes WTF-8 lone surrogates to RFC 8259 JSON, and flushes fixed chunks.

import oct_exec.runtime
import oct_front.lumen
import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
import oct_heap.walk
import oct_object.cell
import oct_object.string
import std.simd

const DefaultSnapshotChunkBytes: int = 4096
const MinSnapshotChunkBytes: int = 64
const MaxStringPreviewBytes: int = 64

// V8 `.heapsnapshot` meta node_types indexes:
// ["hidden","array","string","object","code","closure","regexp","number","native","synthetic","concatenated string","sliced string","symbol","bigint"]
const HsNodeHidden: u32 = 0
const HsNodeArray: u32 = 1
const HsNodeString: u32 = 2
const HsNodeObject: u32 = 3
const HsNodeClosure: u32 = 5
const HsNodeRegExp: u32 = 6
const HsNodeNative: u32 = 8
const HsNodeSynthetic: u32 = 9
const HsNodeConcatString: u32 = 10
const HsNodeSlicedString: u32 = 11
const HsNodeSymbol: u32 = 12
const HsNodeBigInt: u32 = 13

// V8 `.heapsnapshot` meta edge_types indexes:
// ["context","element","property","internal","hidden","shortcut","weak"]
const HsEdgeContext: u32 = 0
const HsEdgeElement: u32 = 1
const HsEdgeProperty: u32 = 2
const HsEdgeInternal: u32 = 3
const HsEdgeHidden: u32 = 4
const HsEdgeWeak: u32 = 6

const HsNodeFieldCount: u32 = 7

/// Configuration for chunked `.heapsnapshot` streaming.
export struct SnapshotOptions {
    /// Target byte size per chunk passed to `SnapshotWriter.WriteChunk` (minimum 64, default 4096).
    export chunk_bytes: int
    /// Whether to follow and include public/image cells reachable from private roots.
    export include_public: bool
    /// Optional secret key slices redacted from all snapshot strings (defense-in-depth).
    export redact_keys: [][]u8
}

const EmptyRedactKeys: [][]u8 = []

/// Default `SnapshotOptions` (4 KiB chunks, `include_public: true`, no extra redact keys).
export SnapshotOptions.Default(): SnapshotOptions {
    return SnapshotOptions(
        chunk_bytes: DefaultSnapshotChunkBytes,
        include_public: true,
        redact_keys: EmptyRedactKeys,
    )
}

/// Summary of a completed `.heapsnapshot` stream.
export struct HeapSnapshotSummary {
    /// Underlying `walk.HeapWalk` summary (for node, edge parity checks).
    export walk: walk.WalkSummary
    /// Total JSON bytes streamed to `SnapshotWriter`.
    export bytes_written: u64
    /// Number of `WriteChunk` calls issued.
    export chunks_written: u32
    /// Number of unique strings emitted in the `"strings"` table.
    export string_count: u32
}

/// Optional `Env`-backed metadata used to enrich `WalkNode` descriptions (`CodeTable`, `Cells`, `JobQueue`).
export view struct SnapshotEnvMeta {
    code: ?&trusted.CodeTable
    cells: ?&string.Cells
    jobs: ?&runtime.JobQueue
    bt: &trusted.BlockTable
    c: &cage.Cage
}

view struct ChunkSink[W: SnapshotWriter] {
    buf: List[u8]
    chunk_bytes: int
    writer: mut W
    bytes_written: u64
    chunks_written: u32
    failed: bool
    oom: bool
}

ChunkSink[W].New(a: &Arena, chunk_bytes: int, writer: mut W): ChunkSink[W] from a, writer {
    sz := if chunk_bytes < MinSnapshotChunkBytes { MinSnapshotChunkBytes } else { chunk_bytes }
    return ChunkSink[W](
        buf: List[u8].New(a),
        chunk_bytes: sz,
        writer: writer,
        bytes_written: 0,
        chunks_written: 0,
        failed: false,
        oom: false,
    )
}

ChunkSink[W].Flush(mut self) {
    if self.failed || self.buf.Len() == 0 {
        return
    }
    items := self.buf.Items()
    if !self.writer.WriteChunk(items) {
        self.failed = true
        return
    }
    self.bytes_written = self.bytes_written +% Trunc[u64](Cast[uint](items.Len()))
    self.chunks_written = self.chunks_written +% 1
    self.buf.Clear()
}

ChunkSink[W].PushByte(mut self, b: u8) {
    if self.failed || self.oom {
        return
    }
    self.buf.Push(b) else {
        self.oom = true
        return
    }
    if self.buf.Len() >= self.chunk_bytes {
        self.Flush()
    }
}

ChunkSink[W].WriteBytes(mut self, bs: []u8) {
    if self.failed || self.oom || bs.Len() == 0 {
        return
    }
    var off := 0
    for off < bs.Len() {
        room := self.chunk_bytes - self.buf.Len()
        rem := bs.Len() - off
        take := if rem < room { rem } else { room }
        for i in 0..take {
            self.buf.Push(bs[off + i]) else {
                self.oom = true
                return
            }
        }
        off += take
        if self.buf.Len() >= self.chunk_bytes {
            self.Flush()
            if self.failed {
                return
            }
        }
    }
}

ChunkSink[W].WriteStr(mut self, s: str) {
    self.WriteBytes(s.AsBytes())
}

ChunkSink[W].WriteU64(mut self, v: u64) {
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
    self.WriteBytes(tmp[k..24])
}

ChunkSink[W].WriteU32(mut self, v: u32) {
    self.WriteU64(u64(v))
}

// Writes a pre-escaped RFC 8259 JSON string body wrapped in double quotes.
ChunkSink[W].WritePreEscapedJsonStr(mut self, escaped: str) {
    self.PushByte(0x22)
    self.WriteStr(escaped)
    self.PushByte(0x22)
}

/// Deduplicated `.heapsnapshot` string table with `SX24` key redaction and WTF-8 -> JSON `\uXXXX` escaping.
/// Entries in `list` are already RFC 8259 JSON-escaped (without outer quotes) so dedup and emission are O(1) per string.
view struct SnapshotStrings {
    a: &Arena
    index_map: Map[str, u32]
    list: List[str]
    scratch: List[u8]
    redact_keys: [][]u8
    oom: bool
}

SnapshotStrings.New(a: &Arena, redact_keys: [][]u8): SnapshotStrings from a, redact_keys {
    var st := SnapshotStrings(
        a: a,
        index_map: Map[str, u32].New(a),
        list: List[str].New(a),
        scratch: List[u8].New(a),
        redact_keys: redact_keys,
        oom: false,
    )
    // Index 0 is conventionally empty string "".
    _ = st.Intern("")
    return st
}

ContainsRedactedKey(bytes: []u8, keys: [][]u8): bool {
    for k in keys {
        if k.Len() == 0 || bytes.Len() < k.Len() {
            continue
        }
        limit := bytes.Len() - k.Len() + 1
        for i in 0..limit {
            if simd.Equal(bytes[i..(i + k.Len())], k) {
                return true
            }
        }
    }
    return false
}

SnapshotStrings.InternBytes(mut self, raw_bytes: []u8): u32 {
    if self.oom {
        return 0
    }
    effective := if ContainsRedactedKey(raw_bytes, self.redact_keys) {
        "[REDACTED]".AsBytes()
    } else {
        raw_bytes
    }
    self.scratch.Clear()
    EscapeWtf8JsonBytes(effective, mut self.scratch) else {
        self.oom = true
        return 0
    }
    key := str.From(self.scratch.Items()) else { "" }
    if existing := self.index_map.Get(&key) {
        return *existing
    }
    esc_bytes := self.scratch.Items()
    var copy := self.a.Slice[u8](esc_bytes.Len()) else {
        self.oom = true
        return 0
    }
    copy.CopyFrom(esc_bytes)
    dup := str.From(copy[..]) else { "" }
    idx := Trunc[u32](Cast[u64](self.list.Len()))
    self.list.Push(dup) else {
        self.oom = true
        return 0
    }
    self.index_map.Set(dup, idx) else {
        self.oom = true
        return 0
    }
    return idx
}

SnapshotStrings.Intern(mut self, raw: str): u32 {
    return self.InternBytes(raw.AsBytes())
}

HsNodeType(node: &walk.WalkNode): u32 {
    if node.is_synthetic {
        return HsNodeSynthetic
    }
    if node.instance_type == cell.InstanceRegExp {
        return HsNodeRegExp
    }
    if node.instance_type == cell.InstanceInternalStringRope {
        return HsNodeConcatString
    }
    if node.instance_type == cell.InstanceInternalStringSlice {
        return HsNodeSlicedString
    }
    return match node.kind {
        .SyntheticRoot { HsNodeSynthetic }
        .Array { HsNodeArray }
        .String { HsNodeString }
        .Function { HsNodeClosure }
        .NativeClass { HsNodeNative }
        .Symbol { HsNodeSymbol }
        .BigInt { HsNodeBigInt }
        .Object { HsNodeObject }
        _ { HsNodeHidden }
    }
}

HsEdgeType(kind: walk.EdgeKind): u32 {
    return match kind {
        .Context { HsEdgeContext }
        .Element { HsEdgeElement }
        .Property { HsEdgeProperty }
        .Internal { HsEdgeInternal }
        .Hidden { HsEdgeHidden }
        .Weak { HsEdgeWeak }
    }
}

// Trims a raw WTF-8 prefix of at most `MaxStringPreviewBytes` so a multi-byte sequence (including a 3-byte lone
// surrogate `0xED 0xA0..0xBF 0x80..0xBF`) is never cut mid-sequence.
TrimWtf8PreviewLen(buf: []u8, total_len: u64): int {
    if total_len <= Cast[u64](MaxStringPreviewBytes) {
        return buf.Len()
    }
    var end := if buf.Len() > MaxStringPreviewBytes { MaxStringPreviewBytes } else { buf.Len() }
    // Back up past any trailing continuation bytes (0x80..0xBF) or incomplete lead byte at the cut boundary.
    var backed := 0
    for end > 0 && backed < 4 && (buf[end - 1] & 0xC0) == 0x80 {
        end -= 1
        backed += 1
    }
    if end > 0 {
        lead := buf[end - 1]
        if lead >= 0xC0 {
            need := if lead >= 0xF0 { 4 } else if lead >= 0xE0 { 3 } else { 2 }
            if (backed + 1) < need {
                end -= 1
            } else {
                // Sequence was complete right at MaxStringPreviewBytes.
                end += backed
            }
        }
    }
    return end
}

// Reads up to 64 raw WTF-8 prefix bytes from a flat, slice, or thin string cell (recovering lone-surrogate WTF-8
// strings that `HeapWalk` skipped because `(aux & 0x03) == 0`).
ReadStringCellWtf8Prefix(cells: &string.Cells, cell_idx: u32, dst: mut []u8): int {
    span := cells.SpanOf(cell_idx) else {
        return 0
    }
    if span.len == 0 {
        return 0
    }
    cap_u64 := Trunc[u64](Cast[uint](dst.Len()))
    take_u64 := if span.len < cap_u64 { span.len } else { cap_u64 }
    take := Cast[int](take_u64)
    if take <= 0 {
        return 0
    }
    cells.ReadBytes(span.idx, span.size, span.off, mut dst[0..take])
    return TrimWtf8PreviewLen(dst[0..take], span.len)
}

// Resolves and interns a node's display name (raw WTF-8 bytes escaped to RFC 8259 JSON via `SnapshotStrings`).
InternNodeName(a: &Arena, node: &walk.WalkNode, meta: ?&SnapshotEnvMeta, strings: mut SnapshotStrings): u32 {
    if node.is_synthetic {
        return strings.Intern(node.name.AsStr())
    }
    if node.kind == walk.NodeKind.Function {
        if node.fn_name.Len() > 0 {
            return strings.Intern(node.fn_name.AsStr())
        }
        if m := meta {
            if c_hdr := m.bt.ReadCell(m.c, node.cell_idx, 24) {
                fn_idx := c_hdr.U32(cage.ObjectHeaderBytes)
                if ct := m.code {
                    if img := ct.States().Verified(fn_idx) {
                        if info := lumen.ImageFunction(img.Bytes()) {
                            if cl := m.cells {
                                if raw_nm := ReadAtomBytes(a, cl, info.name_atom) else { none } {
                                    return strings.InternBytes(raw_nm)
                                }
                            }
                        }
                    }
                }
            }
        }
        return strings.Intern(node.name.AsStr())
    }
    if node.kind == walk.NodeKind.String {
        if node.string_prefix.Len() > 0 {
            return strings.Intern(node.string_prefix.AsStr())
        }
        if m := meta {
            if cl := m.cells {
                var raw_buf: [68]u8 = [0; 68]
                got := ReadStringCellWtf8Prefix(cl, node.cell_idx, mut raw_buf[..])
                if got > 0 {
                    return strings.InternBytes(raw_buf[0..got])
                }
            }
        }
        return strings.Intern(node.name.AsStr())
    }
    return strings.Intern(node.name.AsStr())
}

// Compact O(1)-appendable node record for single-pass O(N + E) `.heapsnapshot` emission.
struct CompactNode {
    ntype: u32
    name_idx: u32
    id: u64
    total_size: u64
    edge_count: u32
    head_edge: i32
    tail_edge: i32
}

// Compact per-node linked-list edge record (`O(1)` attach in `OnEdge`, `O(E)` emit in exact node order).
struct CompactEdge {
    etype: u32
    name_or_index: u32
    to_id: u64
    next_edge: i32
}

/// Single-pass O(N + E) visitor: collects every node and attaches every outgoing edge to its source node's
/// singly-linked edge list in O(1), eliminating both the 3-pass heap walk and the O(synth_nodes * synth_edges) scan.
view struct SinglePassCollector {
    a: &Arena
    strings: SnapshotStrings
    meta: ?&SnapshotEnvMeta
    id_to_ord: Map[u64, u32]
    nodes: List[CompactNode]
    edges: List[CompactEdge]
    oom: bool
}

impl walk.HeapWalkVisitor for SinglePassCollector {
    OnNode(mut self, node: &walk.WalkNode) {
        if self.oom || self.strings.oom {
            return
        }
        ord := Trunc[u32](Cast[u64](self.nodes.Len()))
        name_idx := InternNodeName(self.a, node, self.meta, mut self.strings)
        if self.strings.oom {
            self.oom = true
            return
        }
        self.nodes.Push(CompactNode(
            ntype: HsNodeType(node),
            name_idx: name_idx,
            id: node.id,
            total_size: node.self_size +% node.external_size,
            edge_count: 0,
            head_edge: -1,
            tail_edge: -1,
        )) else {
            self.oom = true
            return
        }
        self.id_to_ord.Set(node.id, ord) else {
            self.oom = true
            return
        }
    }

    OnEdge(mut self, edge: &walk.WalkEdge) {
        if self.oom || self.strings.oom {
            return
        }
        from_ord_ptr := self.id_to_ord.Get(&edge.from_id) else {
            return
        }
        from_idx := Cast[int](*from_ord_ptr)
        if from_idx < 0 || from_idx >= self.nodes.Len() {
            return
        }
        etype := HsEdgeType(edge.kind)
        name_or_idx: u32 = if edge.kind == walk.EdgeKind.Element && edge.has_index {
            edge.index
        } else {
            self.strings.Intern(edge.name.AsStr())
        }
        if self.strings.oom {
            self.oom = true
            return
        }
        edge_idx := Trunc[i32](self.edges.Len())
        self.edges.Push(CompactEdge(
            etype: etype,
            name_or_index: name_or_idx,
            to_id: edge.to_id,
            next_edge: -1,
        )) else {
            self.oom = true
            return
        }
        nd := mut self.nodes.ItemsMut()[from_idx]
        if nd.tail_edge < 0 {
            nd.head_edge = edge_idx
            nd.tail_edge = edge_idx
        } else {
            self.edges.ItemsMut()[Cast[int](nd.tail_edge)].next_edge = edge_idx
            nd.tail_edge = edge_idx
        }
        nd.edge_count = nd.edge_count +% 1
    }
}

WriteSnapshotHeader[W: SnapshotWriter](sink: mut ChunkSink[W], node_count: u32, edge_count: u32) {
    sink.WriteStr("{\"snapshot\":{\"meta\":{\"node_fields\":[\"type\",\"name\",\"id\",\"self_size\",\"edge_count\",\"trace_node_id\",\"detachedness\"],\"node_types\":[[\"hidden\",\"array\",\"string\",\"object\",\"code\",\"closure\",\"regexp\",\"number\",\"native\",\"synthetic\",\"concatenated string\",\"sliced string\",\"symbol\",\"bigint\"],\"string\",\"number\",\"number\",\"number\",\"number\",\"number\"],\"edge_fields\":[\"type\",\"name_or_index\",\"to_node\"],\"edge_types\":[[\"context\",\"element\",\"property\",\"internal\",\"hidden\",\"shortcut\",\"weak\"],\"string_or_number\",\"node\"],\"trace_function_info_fields\":[\"function_id\",\"name\",\"script_name\",\"script_id\",\"line\",\"column\"],\"trace_node_fields\":[\"id\",\"function_info_index\",\"count\",\"size\",\"children\"],\"sample_fields\":[\"timestamp_us\",\"last_assigned_id\"],\"location_fields\":[\"object_index\",\"script_id\",\"line\",\"column\"]},\"node_count\":")
    sink.WriteU32(node_count)
    sink.WriteStr(",\"edge_count\":")
    sink.WriteU32(edge_count)
    sink.WriteStr(",\"trace_function_count\":0},\"nodes\":[")
}

/// Streams a safepoint `.heapsnapshot` over `input` using ephemeral IDs.
export StreamHeapSnapshot[S: halo.RootSource, W: SnapshotWriter](
    a: &Arena,
    input: mut walk.HeapWalkInput[S],
    hooks: &walk.HeapWalkHooks,
    opts: &SnapshotOptions,
    writer: mut W,
): SnapshotError!HeapSnapshotSummary {
    var detached := halo.WalkIdTable.New(a)
    defer detached.Close()
    return try StreamHeapSnapshotWithIds(a, mut *input, hooks, mut detached, opts, mut *writer, none)
}

/// Streams a safepoint `.heapsnapshot` over `input` and `ids` (for stable node IDs across snapshots) in a
/// single O(N + E) heap walk.
export StreamHeapSnapshotWithIds[S: halo.RootSource, W: SnapshotWriter](
    a: &Arena,
    input: mut walk.HeapWalkInput[S],
    hooks: &walk.HeapWalkHooks,
    ids: mut halo.WalkIdTable,
    opts: &SnapshotOptions,
    writer: mut W,
    meta: ?&SnapshotEnvMeta,
): SnapshotError!HeapSnapshotSummary {
    input.include_public = opts.include_public

    var strings := SnapshotStrings.New(a, opts.redact_keys)
    if strings.oom {
        fail OutOfMemory
    }

    // Single O(N + E) walk pass collecting compact nodes, per-node edge lists, and escaped string table.
    var collector := SinglePassCollector(
        a: a,
        strings: strings,
        meta: meta,
        id_to_ord: Map[u64, u32].New(a),
        nodes: List[CompactNode].New(a),
        edges: List[CompactEdge].New(a),
        oom: false,
    )
    summary := try walk.HeapWalkWithIds(a, mut *input, hooks, mut *ids, mut collector)
    if collector.oom || collector.strings.oom {
        fail OutOfMemory
    }

    var sink := ChunkSink[W].New(a, opts.chunk_bytes, mut *writer)
    nodes := collector.nodes.Items()
    edges := collector.edges.Items()
    node_count := Trunc[u32](Cast[u64](nodes.Len()))
    edge_count := Trunc[u32](Cast[u64](edges.Len()))

    WriteSnapshotHeader(mut sink, node_count, edge_count)
    if sink.failed { fail WriteFailed }
    if sink.oom { fail OutOfMemory }

    // Stream `nodes` array in O(N).
    for ni in 0..nodes.Len() {
        if ni > 0 {
            sink.PushByte(0x2C)
        }
        nd := &nodes[ni]
        sink.WriteU32(nd.ntype)
        sink.PushByte(0x2C)
        sink.WriteU32(nd.name_idx)
        sink.PushByte(0x2C)
        sink.WriteU64(nd.id)
        sink.PushByte(0x2C)
        sink.WriteU64(nd.total_size)
        sink.PushByte(0x2C)
        sink.WriteU32(nd.edge_count)
        sink.PushByte(0x2C)
        sink.WriteU32(0)
        sink.PushByte(0x2C)
        sink.WriteU32(0)
        if sink.failed { fail WriteFailed }
        if sink.oom { fail OutOfMemory }
    }

    sink.WriteStr("],\"edges\":[")
    if sink.failed { fail WriteFailed }
    if sink.oom { fail OutOfMemory }

    // Stream `edges` array grouped in exact node emission order in O(N + E).
    var emitted_edges: u32 = 0
    for ni in 0..nodes.Len() {
        var ei := nodes[ni].head_edge
        for ei >= 0 {
            e := &edges[Cast[int](ei)]
            to_ord := if p := collector.id_to_ord.Get(&e.to_id) { *p } else { u32(0) }
            to_node_off := to_ord *% HsNodeFieldCount
            if emitted_edges > 0 {
                sink.PushByte(0x2C)
            }
            sink.WriteU32(e.etype)
            sink.PushByte(0x2C)
            sink.WriteU32(e.name_or_index)
            sink.PushByte(0x2C)
            sink.WriteU32(to_node_off)
            emitted_edges = emitted_edges +% 1
            if sink.failed { fail WriteFailed }
            if sink.oom { fail OutOfMemory }
            ei = e.next_edge
        }
    }

    // Emit empty trace/sample/location sections and pre-escaped `strings` array in O(S).
    sink.WriteStr("],\"trace_function_infos\":[],\"trace_tree\":[],\"samples\":[],\"locations\":[],\"strings\":[")
    str_items := collector.strings.list.Items()
    for si in 0..str_items.Len() {
        if si > 0 {
            sink.PushByte(0x2C)
        }
        sink.WritePreEscapedJsonStr(str_items[si])
        if sink.failed { fail WriteFailed }
        if sink.oom { fail OutOfMemory }
    }
    sink.WriteStr("]}")
    sink.Flush()
    if sink.failed { fail WriteFailed }
    if sink.oom { fail OutOfMemory }

    return HeapSnapshotSummary(
        walk: summary,
        bytes_written: sink.bytes_written,
        chunks_written: sink.chunks_written,
        string_count: Trunc[u32](Cast[u64](str_items.Len())),
    )
}

/// Streams a safepoint `.heapsnapshot` directly from a live `runtime.Env` (covering primary + all linked peer realms
/// `Realm.Peer*` via `runtime.AgentRoots.OfFull`, `env.cycle.WalkIdsMut`, `env.code`, and live `string.Cells`).
export StreamEnvHeapSnapshot[W: SnapshotWriter](
    a: &Arena,
    env: mut runtime.Env,
    opts: &SnapshotOptions,
    writer: mut W,
): SnapshotError!HeapSnapshotSummary {
    var rs_buf := List[u64].New(a)
    defer {
        _ = rs_buf.Done()
    }
    if !runtime.SnapshotRootScope(env.root_scope, mut rs_buf) {
        fail OutOfMemory
    }
    var src := runtime.AgentRoots.OfFull(mut *env.realm, mut *env.jobs, env.ss, env.agent, mut env.global_object, mut rs_buf)
    open_top := env.s.nursery.OpenTop(&*env.s.agent_cx)
    open_block := env.s.nursery.OpenBlock()
    c_ref := env.s.c
    bt_ref := &*env.s.bt
    cells_view := string.Cells(c: c_ref, bt: bt_ref)
    meta := SnapshotEnvMeta(
        code: some(&*env.code),
        cells: some(&cells_view),
        jobs: none,
        bt: bt_ref,
        c: c_ref,
    )
    var input := walk.HeapWalkInput[runtime.AgentRoots](
        c: c_ref,
        bt: bt_ref,
        shapes: env.ss.Table(),
        types: env.types,
        agent_cx: mut *env.s.agent_cx,
        vs: mut *env.vs,
        code_table: &*env.code,
        source: mut src,
        open_top: open_top,
        open_block: open_block,
        include_public: opts.include_public,
    )
    return try StreamHeapSnapshotWithIds(a, mut input, &walk.NoHeapWalkHooks, env.cycle.WalkIdsMut(), opts, mut *writer, some(&meta))
}
