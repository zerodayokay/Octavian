// Why: resolving imports while running dependencies exposes incomplete exports
// in cycles and lets unrelated side effects run before a link error.
// What: an iterative module graph builder shared by source and LUMA modules.
// How: keep only scalar metadata and generation-checked roots between loads.
// Each parser arena can be released before loading the next dependency.

import oct_front.lumen
import oct_heap.word

const MissingNode: int = -1
const NoBindingPin: u64 = 0

struct LinkNode {
    id: u32
    root: u32
    record: u64
    namespace_pin: u64
    first_fn: int
    end_fn: int
    first_request: int
    end_request: int
    first_export: int
    has_tla: bool
}

struct ModuleEdge {
    id: u32
    target: int
}

struct LinkCursor {
    node: int
    next: int
}

view struct LinkGraph {
    a: &Arena
    nodes: List[LinkNode]
    by_id: Map[u32, int]
    made: List[u32]
    edges: List[ModuleEdge]
    bindings: List[LinkBinding]
    aliases: List[LinkAlias]
    imports: List[LinkImport]
    by_name: Map[u64, int]
    temporary: List[u64]
    order: List[int]
    default_atom: u32
    published: bool
}

LinkGraph.New(a: &Arena, default_atom: u32): LinkGraph from a {
    return LinkGraph(
        a: a, nodes: List[LinkNode].New(a), by_id: Map[u32, int].New(a),
        made: List[u32].New(a), edges: List[ModuleEdge].New(a),
        bindings: List[LinkBinding].New(a), aliases: List[LinkAlias].New(a),
        imports: List[LinkImport].New(a), by_name: Map[u64, int].New(a),
        temporary: List[u64].New(a), order: List[int].New(a),
        default_atom: default_atom, published: false,
    )
}

// Temporary roots protect namespaces and raw export cells during discovery.
// Once published, the per-function module record owns all live references.
LinkGraph.Hold(mut self, env: mut Env, v: word.Value): ?u64 {
    pin := PinJobRootGen(env, v) else { return none }
    self.temporary.Push(pin) else {
        _ = UnpinJobRootGen(env, pin)
        return none
    }
    return some(pin)
}

LinkGraph.ReleaseLinkRoots(&self, env: mut Env) {
    for pin in self.temporary.Items() {
        _ = UnpinJobRootGen(env, pin)
    }
    if !self.published {
        for node in self.nodes.Items() {
            if node.record != NoBindingPin {
                _ = UnpinJobRootGen(env, node.record)
            }
        }
    }
}

// ECMA-262 16.2.1.6.1 LoadRequestedModules
// A node is staged before any of its edges are followed. A back edge
// identifies the same record without re-entering the parser or VM.
LinkGraph.Discover(mut self, env: mut Env): word.Value {
    var stack := List[LinkCursor].New(self.a)
    stack.Push(LinkCursor(node: 0, next: self.nodes.Items()[0].first_request)) else {
        return Fault(env, OutOfMemory)
    }
    for stack.Len() != 0 {
        top := stack.Len() - 1
        cursor := stack.Items()[top]
        node := self.nodes.Items()[cursor.node]
        if cursor.next == node.end_request {
            self.order.Push(cursor.node) else {
                return Fault(env, OutOfMemory)
            }
            _ = stack.Pop()
            continue
        }
        stack.ItemsMut()[top].next += 1
        edge := self.edges.Items()[cursor.next]
        if edge.target != MissingNode {
            continue
        }
        if existing := self.by_id.Get(&edge.id) {
            self.edges.ItemsMut()[cursor.next].target = *existing
            continue
        }
        child := self.nodes.Len()
        result := LoadHostModule(env, edge.id, some(mut *self))
        if word.IsSentinel(result) {
            return result
        }
        if self.nodes.Len() == child {
            // An already loaded module, JSON module or synthetic host export.
            registered := self.External(env, edge.id, result)
            if word.IsSentinel(registered) {
                return registered
            }
        }
        self.edges.ItemsMut()[cursor.next].target = child
        loaded := self.nodes.Items()[child]
        if loaded.record != NoBindingPin {
            stack.Push(LinkCursor(node: child, next: loaded.first_request)) else {
                return Fault(env, OutOfMemory)
            }
        }
    }
    return word.Undefined
}

LinkGraph.External(mut self, env: mut Env, id: u32, ns: word.Value): word.Value {
    if !word.IsObject(ns) {
        return ThrowIn(env, ErrorKind.SyntaxError, "Imported module did not resolve to an object")
    }
    pin := self.Hold(env, ns) else {
        return Fault(env, OutOfMemory)
    }
    idx := self.nodes.Len()
    self.nodes.Push(LinkNode(
        id: id, root: 0, record: NoBindingPin, namespace_pin: pin,
        first_fn: 0, end_fn: 0, first_request: 0, end_request: 0,
        first_export: MissingNode, has_tla: false,
    )) else {
        return Fault(env, OutOfMemory)
    }
    if id != 0 {
        self.by_id.Set(id, idx) else {
            return Fault(env, OutOfMemory)
        }
    }
    return self.ReadExternalExports(env, idx)
}

// Copy the small linking tables. No parse tree or source buffer is retained.
LinkGraph.Stage(mut self, env: mut Env, cm: &lumen.CompiledModule, made: []u32, id: u32): word.Value {
    rec := AllocateModuleRecord(env, cm, id)
    if word.IsSentinel(rec) {
        return rec
    }
    pin := PinJobRootGen(env, rec) else {
        return Fault(env, OutOfMemory)
    }
    idx := self.nodes.Len()
    first := self.edges.Len()
    self.nodes.Push(LinkNode(
        id: id, root: cm.root_fn, record: pin, namespace_pin: NoBindingPin,
        first_fn: self.made.Len(), end_fn: self.made.Len() + made.Len(),
        first_request: first, end_request: first + cm.requests.Len(),
        first_export: MissingNode, has_tla: cm.has_tla,
    )) else {
        _ = UnpinJobRootGen(env, pin)
        return Fault(env, OutOfMemory)
    }
    if id != 0 {
        self.by_id.Set(id, idx) else {
            return Fault(env, OutOfMemory)
        }
    }
    self.made.Extend(made) else {
        return Fault(env, OutOfMemory)
    }
    ns := RecordValue(&*env, pin, ModSlotNamespace)
    ns_pin := self.Hold(env, ns) else {
        return Fault(env, OutOfMemory)
    }
    self.nodes.ItemsMut()[idx].namespace_pin = ns_pin
    for i in 0..cm.requests.Len() {
        spec := str.From(cm.requests[i].specifier) else {
            return ThrowIn(env, ErrorKind.SyntaxError, "Invalid module specifier")
        }
        attrs := StaticImportAttributes(env, cm.requests[i].attrs)
        if word.IsSentinel(attrs) {
            return attrs
        }
        var resolved: u32 = 0
        direct := ResolveModuleTarget(env, id, spec, attrs, mut resolved)
        if word.IsSentinel(direct) {
            return direct
        }
        var target := MissingNode
        if !word.IsUndefined(direct) {
            target = self.nodes.Len()
            registered := self.External(env, 0, direct)
            if word.IsSentinel(registered) {
                return registered
            }
        }
        self.edges.Push(ModuleEdge(id: resolved, target: target)) else {
            return Fault(env, OutOfMemory)
        }
    }
    status := self.DeclareBindings(env, idx, cm)
    if word.IsSentinel(status) {
        return status
    }
    return GetPinnedJobRootGen(&*env, ns_pin)
}

RecordValue(env: &Env, handle: u64, slot: u32): word.Value {
    mr := GetPinnedJobRootGen(env, handle)
    return CaptureListAtIn(env, word.RefIndex(mr), ModRecLen, slot)
}

// Register only after all resolution checks succeeded. The caller runs the
// entry script, after the dependencies in left-to-right DFS postorder.
InitCompiledModule(env: mut Env, cm: &lumen.CompiledModule, made: []u32, mod_id: u32): word.Value {
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    def := env.s.InternBytes(env.atoms, b"default") else {
        return Fault(env, OutOfMemory)
    }
    var graph := LinkGraph.New(&sc, def)
    defer graph.ReleaseLinkRoots(env)
    root := graph.Stage(env, cm, made, mod_id)
    if word.IsSentinel(root) {
        return root
    }
    loaded := graph.Discover(env)
    if word.IsSentinel(loaded) {
        return loaded
    }
    linked := graph.ResolveBindings(env)
    if word.IsSentinel(linked) {
        return linked
    }
    registered := graph.PublishModules(env)
    if word.IsSentinel(registered) {
        return registered
    }
    graph.published = true
    for idx in graph.order.Items() {
        node := graph.nodes.Items()[idx]
        init := InstantiateModule(env, node)
        if word.IsSentinel(init) {
            return init
        }
    }
    for idx in graph.order.Items() {
        if idx == 0 {
            continue
        }
        node := graph.nodes.Items()[idx]
        _ = RunScript(env, node.root, true) else err {
            for entry in graph.nodes.Items() {
                if entry.record != NoBindingPin {
                    ClearModIdCache(env, entry.id)
                }
            }
            return ModuleLoadFailure(env, err)
        }
    }
    return GetPinnedJobRootGen(&*env, graph.nodes.Items()[0].namespace_pin)
}

ModuleLoadFailure(env: mut Env, err: ScriptError): word.Value {
    return match err {
        ScriptThrow(phase) {
            if phase == Phase.Runtime {
                env.jobs.mod_link_runtime_throw = true
            }
            word.Exc
        }
        ScriptTerminated { word.Term }
        OutOfMemory { Fault(env, OutOfMemory) }
        _ { InternalIn(env) }
    }
}
