// Why: heap inspection, retention graphs, and snapshot builders need zero-JS-allocation data structures and upward description hooks.
// What: `MaxNameBufBytes`, `NameBuf`, `EmptyNameBuf`, `NodeKind`, `SyntheticRootKind`, `EdgeKind`, `CellDescription`, `EdgeQuery`, `EdgeDescription`, `DescribeCellFn`, `DescribeEdgeFn`, `HeapWalkHooks`, `NoHeapWalkHooks`, `WalkNode`, `WalkEdge`, `HeapWalkVisitor`, `WalkGraph`, `WalkSummary`, and `HeapWalkInput`.
// How: stores labels in fixed 128-byte UTF-8 `NameBuf`s, stores graph data in caller arenas, and isolates upward object/edge descriptions behind plain-word `HeapWalkHooks`.

import cage
import cx
import halo
import stack
import trusted

/// Maximum UTF-8 byte length stored inline in a `NameBuf`.
export const MaxNameBufBytes: int = 128

/// Fixed-capacity inline UTF-8 name buffer used for node and edge labels without JS-heap allocation (HW3).
export struct NameBuf {
    bytes: [128]u8
    len: u8
}

/// Empty `NameBuf`.
export const EmptyNameBuf: NameBuf = NameBuf(bytes: [0; 128], len: 0)

/// Constructs a `NameBuf` from `s`, truncating cleanly at a UTF-8 code-point boundary if longer than 128 bytes.
export NameBuf.FromStr(s: str): NameBuf {
    var out := EmptyNameBuf
    out.Set(s)
    return out
}

/// Clamps `src` to a valid UTF-8 code-point boundary at most `max_bytes` bytes when truncation occurs.
ClampUtf8PrefixLen(src: []u8, max_bytes: int): int {
    limit := if max_bytes > MaxNameBufBytes {
        MaxNameBufBytes
    } else if max_bytes < 0 {
        0
    } else {
        max_bytes
    }
    n := src.Len()
    if n <= limit {
        return n
    }
    var i := limit
    for i > 0 && (src[i - 1] & 0xC0) == 0x80 {
        i -= 1
    }
    if i == 0 {
        return 0
    }
    start := i - 1
    lead := src[start]
    need := if (lead & 0x80) == 0 {
        1
    } else if (lead & 0xE0) == 0xC0 {
        2
    } else if (lead & 0xF0) == 0xE0 {
        3
    } else if (lead & 0xF8) == 0xF0 {
        4
    } else {
        1
    }
    if start + need <= limit {
        return start + need
    }
    return start
}

/// Replaces the contents of this `NameBuf` with `s` (UTF-8 safe truncation at 128 bytes).
export NameBuf.Set(mut self, s: str) {
    src := s.AsBytes()
    n := ClampUtf8PrefixLen(src, MaxNameBufBytes)
    for i in 0..n {
        self.bytes[i] = src[i]
    }
    self.len = Trunc[u8](Cast[u64](n))
}

/// Sets this `NameBuf` to raw ASCII/UTF-8 bytes truncated at a UTF-8 boundary of at most `max_bytes`; false if invalid.
export NameBuf.SetUtf8Prefix(mut self, src: []u8, max_bytes: int): bool {
    n := ClampUtf8PrefixLen(src, max_bytes)
    _ = str.From(src[0..n]) else {
        self.len = 0
        return false
    }
    for i in 0..n {
        self.bytes[i] = src[i]
    }
    self.len = Trunc[u8](Cast[u64](n))
    return true
}

/// Sets this `NameBuf` to raw ASCII/UTF-8 bytes if valid UTF-8, otherwise leaves it empty.
export NameBuf.SetUtf8Bytes(mut self, src: []u8): bool {
    return self.SetUtf8Prefix(src, MaxNameBufBytes)
}

/// Sets this `NameBuf` to the decimal formatting of `v`.
export NameBuf.SetU32(mut self, v: u32) {
    if v == 0 {
        self.bytes[0] = 0x30
        self.len = 1
        return
    }
    var tmp: [16]u8 = [0; 16]
    var k := 0
    var x := v
    for x != 0 && k < 16 {
        d := Trunc[u8](x % 10)
        tmp[k] = 0x30 +% d
        k += 1
        x = x / 10
    }
    for i in 0..k {
        self.bytes[i] = tmp[k - 1 - i]
    }
    self.len = Trunc[u8](Cast[u64](k))
}

/// Sets this `NameBuf` to `<prefix><index>`.
export NameBuf.SetIndexed(mut self, prefix: str, idx: u32) {
    self.Set(prefix)
    var num := EmptyNameBuf
    num.SetU32(idx)
    cur := Cast[int](self.len)
    add := Cast[int](num.len)
    take := if cur + add > MaxNameBufBytes { MaxNameBufBytes - cur } else { add }
    for i in 0..take {
        self.bytes[cur + i] = num.bytes[i]
    }
    self.len = Trunc[u8](Cast[u64](cur + take))
}

/// Returns a borrowed `str` view over the stored UTF-8 bytes.
export NameBuf.AsStr(&self): str from self {
    n := Cast[int](self.len)
    if n == 0 {
        return ""
    }
    return str.From(self.bytes[0..n]) else { "" }
}

/// Number of UTF-8 bytes currently held.
export NameBuf.Len(&self): int {
    return Cast[int](self.len)
}

/// True iff this buffer's text equals `other`.
export NameBuf.Equals(&self, other: str): bool {
    return self.AsStr() == other
}

/// High-level node classification reported by `HeapWalk` (HW1).
export enum NodeKind {
    /// Synthetic GC root node (hub, VM stack frame, handles, globals, pending, realm, trusted, marking-only).
    SyntheticRoot
    /// Ordinary or exotic JavaScript object.
    Object
    /// JavaScript Array object.
    Array
    /// JavaScript function / closure object.
    Function
    /// String cell (flat, rope, slice, or thin).
    String
    /// Symbol cell.
    Symbol
    /// BigInt cell.
    BigInt
    /// Closure capture box cell (CL3).
    ClosureCell
    /// Dynamic scope environment `DynEnv` (CL4).
    DynEnv
    /// Elements or overflow store cell.
    Store
    /// Property accessor pair cell (PR2).
    AccessorPair
    /// Embedder native class instance.
    NativeClass
    /// Other engine-internal cell.
    Internal
}

/// Synthetic root category reported for `NodeKind.SyntheticRoot` nodes (HW1).
export enum SyntheticRootKind {
    /// Synthetic hub node connecting to every active root category and VM stack frame.
    RootHub
    /// Individual Lumen/native VM stack frame.
    VmStackFrame
    /// Handle scopes (`RootKind.Handles`).
    Handles
    /// Global table (`RootKind.Globals`).
    Globals
    /// Pending exception (`RootKind.Pending`).
    Pending
    /// Realm records (`RootKind.Realm`).
    Realm
    /// Trusted roots (`RootKind.Trusted`).
    Trusted
    /// Marking-only roots (`RootKind.MarkingOnly`, e.g., shape prototypes).
    MarkingOnly
}

/// Edge classification reported by `HeapWalk` (HW1).
export enum EdgeKind {
    /// Named property slot (inline or overflow).
    Property
    /// Indexed array or elements-store element.
    Element
    /// Internal field (`elements`, `overflow`, `outer`, `get`/`set`, etc.).
    Internal
    /// Function closure capture variable (`01 CL8`).
    Context
    /// Weak reference (`WeakRef.target`, `WeakMap`/`WeakSet` weak key, `FinalizationRegistry` target/token).
    Weak
    /// Hidden engine edge (`WeakMap`/`WeakSet` backing table, synthetic root link).
    Hidden
}

/// Node metadata populated by `HeapWalk` and refined by `DescribeCellFn`.
export struct CellDescription {
    /// High-level node kind.
    export kind: NodeKind
    /// Instance type ID (0 for synthetic nodes).
    export instance_type: u16
    /// Shape or internal layout ID from word 0.
    export shape_id: u32
    /// Self byte size in the object cage.
    export self_size: u64
    /// Optional external byte size reported by `describe_cell`.
    export external_size: u64
    /// Class/constructor name or internal layout name.
    export name: NameBuf
    /// Prefix characters for string cells (HW1).
    export string_prefix: NameBuf
    /// Function name for function cells (HW1).
    export fn_name: NameBuf
    /// Source URL/path for function cells (HW1).
    export source_url: NameBuf
    /// 1-based source line for function cells.
    export source_line: u32
    /// 1-based source column for function cells.
    export source_col: u32
    /// True when `source_url`/`source_line`/`source_col` hold a valid function source position.
    export has_source_pos: bool
}

/// Query context passed to `DescribeEdgeFn` when naming an outgoing edge from a heap cell (HW1, CL8).
export struct EdgeQuery {
    /// Default edge kind derived from `CellPlan`.
    export edge_kind: EdgeKind
    /// Byte offset of the traced field within the holder cell.
    export field_off: u64
    /// Slot, element, capture, or fixed-internal index within its section.
    export slot_or_index: u32
    /// Shape descriptor property key ID (bits 0..31) for inline slots when available, else 0.
    export prop_key_id: u32
    /// Cage index of the edge target cell.
    export target_idx: u32
    /// Function index for function/closure-capture cells (`CL8`), else 0.
    export fn_index: u32
}

/// Edge label populated by `HeapWalk` and refined by `DescribeEdgeFn` (HW1).
export struct EdgeDescription {
    /// Edge kind.
    export kind: EdgeKind
    /// Edge label (property key, field name, capture variable name, etc.).
    export name: NameBuf
    /// Numeric element index when `has_index` is true.
    export index: u32
    /// True when this edge carries a numeric element/entry index.
    export has_index: bool
}

/// Plain-word cell-description hook signature: `(cx, ctx, cell_idx, out)`.
export type DescribeCellFn = fn(&cx.Cx, uint, u32, mut CellDescription): void

/// Plain-word edge-description hook signature: `(cx, ctx, holder_idx, query, out)`.
export type DescribeEdgeFn = fn(&cx.Cx, uint, u32, &EdgeQuery, mut EdgeDescription): void

/// Upward hooks passed to `HeapWalk` for class names, property keys, `CL8` variable names, and source positions.
export struct HeapWalkHooks {
    /// Opaque context word forwarded to `describe_cell` and `describe_edge`.
    export ctx: uint
    /// Optional cell description callback.
    export describe_cell: ?DescribeCellFn
    /// Optional edge naming callback.
    export describe_edge: ?DescribeEdgeFn
}

/// Default empty `HeapWalkHooks` using built-in instance-type and layout labels.
export const NoHeapWalkHooks: HeapWalkHooks = HeapWalkHooks(ctx: 0, describe_cell: none, describe_edge: none)

/// Node record handed to `HeapWalkVisitor.OnNode` (HW1).
export struct WalkNode {
    /// Stable node ID (odd for heap cells, even for synthetic roots; HW2).
    export id: u64
    /// Cage index (0 for synthetic root nodes).
    export cell_idx: u32
    /// True for synthetic root nodes.
    export is_synthetic: bool
    /// Root category when `is_synthetic` is true.
    export synthetic_kind: SyntheticRootKind
    /// Zero-based VM stack frame index when `synthetic_kind == VmStackFrame`.
    export frame_index: u32
    /// High-level node kind.
    export kind: NodeKind
    /// Instance type ID.
    export instance_type: u16
    /// Shape/layout ID.
    export shape_id: u32
    /// Self byte size in the object cage.
    export self_size: u64
    /// External memory size associated with this node.
    export external_size: u64
    /// Number of outgoing edges that will be emitted for this node.
    export edge_count: u32
    /// Node class/type name.
    export name: NameBuf
    /// String prefix for string cells.
    export string_prefix: NameBuf
    /// Function name for function cells.
    export fn_name: NameBuf
    /// Source URL/filename for function cells.
    export source_url: NameBuf
    /// Source line for function cells.
    export source_line: u32
    /// Source column for function cells.
    export source_col: u32
    /// True if function source position is populated.
    export has_source_pos: bool
}

/// Edge record handed to `HeapWalkVisitor.OnEdge` (HW1).
export struct WalkEdge {
    /// Source node ID.
    export from_id: u64
    /// Target node ID.
    export to_id: u64
    /// Source cage index (0 for synthetic root sources).
    export from_idx: u32
    /// Target cage index (0 for synthetic-to-synthetic hub edges).
    export to_idx: u32
    /// Edge classification.
    export kind: EdgeKind
    /// Edge name (property key, element index text, field name, CL8 capture variable name, etc.).
    export name: NameBuf
    /// Numeric index for element edges.
    export index: u32
    /// True when `index` is meaningful.
    export has_index: bool
}

/// Streaming visitor receiving nodes and edges from `HeapWalk` without allocating in the walked heap (HW1, HW3).
export interface HeapWalkVisitor {
    /// Called once per reachable node (synthetic root or live cell).
    OnNode(mut self, node: &WalkNode)
    /// Called once per outgoing edge from a node.
    OnEdge(mut self, edge: &WalkEdge)
}

/// In-arena collected graph implementing `HeapWalkVisitor` for tests and bounded snapshot inspection (HW3).
export linear view struct WalkGraph {
    /// All emitted nodes in walk order.
    export nodes: List[WalkNode]
    /// All emitted edges in walk order.
    export edges: List[WalkEdge]
}

/// Creates an empty `WalkGraph` backed by `a`.
export WalkGraph.New(a: &Arena): WalkGraph from a {
    return WalkGraph(nodes: List[WalkNode].New(a), edges: List[WalkEdge].New(a))
}

/// Releases all lists owned by this `WalkGraph`.
export WalkGraph.Close(self) {
    WalkGraph(nodes, edges) := self
    _ = nodes.Done()
    _ = edges.Done()
}

/// Looks up the emitted node for heap cell `cell_idx`, or none.
export WalkGraph.FindNodeByCell(&self, cell_idx: u32): ?WalkNode {
    for n in self.nodes.Items() {
        if !n.is_synthetic && n.cell_idx == cell_idx {
            return some(n)
        }
    }
    return none
}

/// Looks up the emitted node with ID `id`, or none.
export WalkGraph.FindNodeById(&self, id: u64): ?WalkNode {
    for n in self.nodes.Items() {
        if n.id == id {
            return some(n)
        }
    }
    return none
}

/// Counts outgoing edges from node ID `from_id`.
export WalkGraph.EdgeCountFrom(&self, from_id: u64): int {
    var c := 0
    for e in self.edges.Items() {
        if e.from_id == from_id {
            c += 1
        }
    }
    return c
}

/// Collects all outgoing edges from node ID `from_id` into `out`.
export WalkGraph.EdgesFrom(&self, from_id: u64, out: mut List[WalkEdge]): OutOfMemory!void {
    out.Clear()
    for e in self.edges.Items() {
        if e.from_id == from_id {
            try out.Push(e)
        }
    }
}

impl HeapWalkVisitor for WalkGraph {
    OnNode(mut self, node: &WalkNode) {
        self.nodes.Push(*node) else {}
    }

    OnEdge(mut self, edge: &WalkEdge) {
        self.edges.Push(*edge) else {}
    }
}

/// Summary counts returned by `HeapWalk` (HW1, HW3).
export struct WalkSummary {
    /// Total nodes emitted (`synthetic_nodes + cell_nodes`).
    export node_count: u32
    /// Total edges emitted (`hub_edges + root_edges + cell_edges`).
    export edge_count: u32
    /// Synthetic root nodes emitted.
    export synthetic_nodes: u32
    /// Live heap cell nodes emitted (comparable to HV1 reachability census).
    export cell_nodes: u32
    /// Synthetic RootHub -> root category/frame links.
    export hub_edges: u32
    /// Root -> heap cell edges (comparable to HV1 `TakeCensus` root reference counts).
    export root_edges: u32
    /// Heap cell -> heap cell edges (strong + live weak edges).
    export cell_edges: u32
    /// Weak edges emitted.
    export weak_edges: u32
    /// Sum of `self_size` across all reachable heap cells.
    export total_self_bytes: u64
    /// References or cells that could not be sized cleanly (0 on a sound heap; G1).
    export unsized: u32
    /// True if `stack.WalkRoots` encountered a broken VM stack.
    export broken_stack: bool
}

/// Inputs required to walk an agent's live heap at a safepoint (HW1).
export view struct HeapWalkInput[S: halo.RootSource] {
    /// Object cage.
    export c: &cage.Cage
    /// Block descriptors and side bitmaps.
    export bt: &trusted.BlockTable
    /// Cluster shape table.
    export shapes: &trusted.ShapeTable
    /// Cluster instance-type table.
    export types: &trusted.InstanceTypeTable
    /// Agent context (read-only during walk).
    export agent_cx: mut cx.Cx
    /// Agent VM stack (read-only during walk).
    export vs: mut stack.VmStack
    /// Cluster code table.
    export code_table: &trusted.CodeTable
    /// Agent root source (read-only during walk).
    export source: mut S
    /// Open nursery block bump cursor index (`Nursery.OpenTop`).
    export open_top: u32
    /// Open nursery block index (`Nursery.OpenBlock`).
    export open_block: u32
    /// When true (HW1 default), follows and reports public/image cells reached from private roots.
    /// Set false to restrict strictly to the agent's private blocks (e.g. matching private-only `CheckMarked`).
    export include_public: bool
}

// Synthetic root node IDs (even positive integers; cell IDs are odd >= 3).
const RootIdHub: u64 = 2
const RootIdHandles: u64 = 4
const RootIdGlobals: u64 = 6
const RootIdPending: u64 = 8
const RootIdRealm: u64 = 10
const RootIdTrusted: u64 = 12
const RootIdMarkingOnly: u64 = 14
const RootIdFrameBase: u64 = 18

SyntheticKindToId(k: halo.RootKind): u64 {
    return match k {
        .Handles { RootIdHandles }
        .Globals { RootIdGlobals }
        .Pending { RootIdPending }
        .Realm { RootIdRealm }
        .Trusted { RootIdTrusted }
        .MarkingOnly { RootIdMarkingOnly }
        _ { RootIdHub }
    }
}

SyntheticKindToEnum(k: halo.RootKind): SyntheticRootKind {
    return match k {
        .Handles { SyntheticRootKind.Handles }
        .Globals { SyntheticRootKind.Globals }
        .Pending { SyntheticRootKind.Pending }
        .Realm { SyntheticRootKind.Realm }
        .Trusted { SyntheticRootKind.Trusted }
        .MarkingOnly { SyntheticRootKind.MarkingOnly }
        _ { SyntheticRootKind.RootHub }
    }
}

SyntheticKindName(k: SyntheticRootKind): str {
    return match k {
        .RootHub { "(GC roots)" }
        .VmStackFrame { "(VM frame)" }
        .Handles { "(Handles)" }
        .Globals { "(Globals)" }
        .Pending { "(Pending)" }
        .Realm { "(Realm)" }
        .Trusted { "(Trusted)" }
        .MarkingOnly { "(Prototypes)" }
    }
}
