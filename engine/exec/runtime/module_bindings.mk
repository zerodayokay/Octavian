// Why: two export paths can denote the same live binding. A conflicting
// pair of star exports must be omitted and any named import must fail.
// What: cyclic ResolveExport and initialization of import slots.
// How: explicit names always win. Propagate identities to a fixed point
// before validating aliases, keeping one entry per (module, export name).

import oct_front.lumen
import oct_heap.word
import oct_object.closure

struct LinkBinding {
    name: u32
    pin: u64
    explicit: bool
    ambiguous: bool
    next: int
}

struct LinkAlias {
    owner: int
    edge: int
    incoming: u32
    outgoing: u32
    namespace: bool
    star: bool
}

struct LinkImport {
    owner: int
    edge: int
    incoming: u32
    slot: u32
    namespace: bool
}

LinkNameKey(owner: int, atom: u32): u64 {
    return (Cast[u64](owner) << 32) | u64(atom)
}

LinkGraph.AddBinding(mut self, owner: int, name: u32, pin: u64, explicit: bool, ambiguous: bool): OutOfMemory!void {
    prior := self.nodes.Items()[owner].first_export
    idx := self.bindings.Len()
    try self.bindings.Push(LinkBinding(name: name, pin: pin, explicit: explicit, ambiguous: ambiguous, next: prior))
    try self.by_name.Set(LinkNameKey(owner, name), idx)
    self.nodes.ItemsMut()[owner].first_export = idx
}

LinkGraph.ReadExternalExports(mut self, env: mut Env, idx: int): word.Value {
    ns_pin := self.nodes.Items()[idx].namespace_pin
    ns := GetPinnedJobRootGen(&*env, ns_pin)
    if !IsModuleNamespaceObj(&*env, word.RefIndex(ns)) {
        return word.Undefined
    }
    entries := ModuleNsEntriesIdx(&*env, word.RefIndex(ns))
    n := CaptureListLenIn(&*env, entries)
    var i: u32 = 0
    for i +% 1 < n {
        current := ModuleNsEntriesIdx(&*env, word.RefIndex(GetPinnedJobRootGen(&*env, ns_pin)))
        key := CaptureListAtIn(&*env, current, n, i)
        name := word.RefIndex(key)
        raw := CaptureListAtIn(&*env, current, n, i +% 1)
        pin := self.Hold(env, raw) else {
            return Fault(env, OutOfMemory)
        }
        self.AddBinding(idx, name, pin, true, false) else {
            return Fault(env, OutOfMemory)
        }
        i += 2
    }
    return word.Undefined
}

LinkGraph.DeclareAlias(mut self, alias: LinkAlias): OutOfMemory!void {
    try self.aliases.Push(alias)
    if !alias.star {
        try self.AddBinding(alias.owner, alias.outgoing, NoBindingPin, true, false)
    }
}

// Module imports occupy dense slots. Re-exporting one of these slots
// forwards the original binding, including a namespace object, not the
// uninitialized cell allocated while staging this module.
LinkGraph.DeclareBindings(mut self, env: mut Env, owner: int, cm: &lumen.CompiledModule): word.Value {
    node := self.nodes.Items()[owner]
    var imported := Map[u32, int].New(self.a)
    for imp in cm.imports {
        if imp.local_slot >= cm.module_var_count || int(imp.request_index) >= cm.requests.Len() {
            return InternalIn(env)
        }
        name := if imp.is_default { self.default_atom } else { imp.import_atom }
        imported.Set(imp.local_slot, self.imports.Len()) else {
            return Fault(env, OutOfMemory)
        }
        self.imports.Push(LinkImport(
            owner: owner, edge: node.first_request + int(imp.request_index),
            incoming: name, slot: imp.local_slot, namespace: imp.is_namespace,
        )) else {
            return Fault(env, OutOfMemory)
        }
    }
    for local in cm.local_exports {
        if local.local_slot >= cm.module_var_count {
            return InternalIn(env)
        }
        if pos := imported.Get(&local.local_slot) {
            imp := self.imports.Items()[*pos]
            self.DeclareAlias(LinkAlias(
                owner: owner, edge: imp.edge, incoming: imp.incoming,
                outgoing: local.export_atom, namespace: imp.namespace, star: false,
            )) else {
                return Fault(env, OutOfMemory)
            }
        } else {
            cells := RecordValue(&*env, node.record, ModSlotCells)
            raw := CaptureListAtIn(&*env, word.RefIndex(cells), cm.module_var_count, local.local_slot)
            pin := self.Hold(env, raw) else {
                return Fault(env, OutOfMemory)
            }
            self.AddBinding(owner, local.export_atom, pin, true, false) else {
                return Fault(env, OutOfMemory)
            }
        }
    }
    for indirect in cm.indirect_exports {
        if int(indirect.request_index) >= cm.requests.Len() {
            return InternalIn(env)
        }
        self.DeclareAlias(LinkAlias(
            owner: owner, edge: node.first_request + int(indirect.request_index),
            incoming: indirect.import_atom, outgoing: indirect.export_atom, namespace: false, star: false,
        )) else {
            return Fault(env, OutOfMemory)
        }
    }
    for star in cm.star_exports {
        if int(star.request_index) >= cm.requests.Len() {
            return InternalIn(env)
        }
        named := star.as_atom != lumen.ImageNoAtom && star.as_atom != 0
        self.DeclareAlias(LinkAlias(
            owner: owner, edge: node.first_request + int(star.request_index),
            incoming: lumen.ImageNoAtom, outgoing: star.as_atom, namespace: named, star: !named,
        )) else {
            return Fault(env, OutOfMemory)
        }
    }
    return word.Undefined
}

// A particular (module, name) changes only from unresolved to resolved
// to ambiguous. Two paths to the same cell do not introduce ambiguity.
LinkGraph.MergeBinding(mut self, env: &Env, owner: int, name: u32, pin: u64, ambiguous: bool, star: bool): OutOfMemory!bool {
    if pin == NoBindingPin && !ambiguous {
        return false
    }
    key := LinkNameKey(owner, name)
    pos := self.by_name.Get(&key) else {
        try self.AddBinding(owner, name, pin, !star, ambiguous)
        return true
    }
    dest := mut self.bindings.ItemsMut()[*pos]
    if dest.ambiguous || (star && dest.explicit) {
        return false
    }
    if ambiguous {
        dest.ambiguous = true
        return true
    }
    if dest.pin == NoBindingPin {
        dest.pin = pin
        return true
    }
    if pin == dest.pin || GetPinnedJobRootGen(env, pin) == GetPinnedJobRootGen(env, dest.pin) {
        return false
    }
    dest.ambiguous = true
    return true
}

// Synthetic namespaces supplied as plain host objects have no export
// table. Obtain a named property at most once, before propagation.
LinkGraph.ReadHostBinding(mut self, env: mut Env, source: int, name: u32): word.Value {
    node := self.nodes.Items()[source]
    if node.record != NoBindingPin {
        return word.Undefined
    }
    key := LinkNameKey(source, name)
    if self.by_name.Get(&key).IsSome() {
        return word.Undefined
    }
    ns := GetPinnedJobRootGen(&*env, node.namespace_pin)
    if IsModuleNamespaceObj(&*env, word.RefIndex(ns)) {
        return word.Undefined
    }
    val := GenericGetNamed(env, ns, name)
    if word.IsSentinel(val) {
        return val
    }
    pin := self.Hold(env, val) else {
        return Fault(env, OutOfMemory)
    }
    self.AddBinding(source, name, pin, true, false) else {
        return Fault(env, OutOfMemory)
    }
    return word.Undefined
}

LinkGraph.Propagate(mut self, env: &Env, alias: LinkAlias): OutOfMemory!bool {
    source := self.edges.Items()[alias.edge].target
    if alias.namespace {
        pin := self.nodes.Items()[source].namespace_pin
        return try self.MergeBinding(env, alias.owner, alias.outgoing, pin, false, false)
    }
    if !alias.star {
        key := LinkNameKey(source, alias.incoming)
        pos := self.by_name.Get(&key) else { return false }
        entry := self.bindings.Items()[*pos]
        return try self.MergeBinding(env, alias.owner, alias.outgoing, entry.pin, entry.ambiguous, false)
    }
    var changed := false
    var i := self.nodes.Items()[source].first_export
    for i != MissingNode {
        entry := self.bindings.Items()[i]
        if entry.name != self.default_atom {
            added := try self.MergeBinding(env, alias.owner, entry.name, entry.pin, entry.ambiguous, true)
            changed = changed || added
        }
        i = entry.next
    }
    return changed
}

// ECMA-262 16.2.1.7.2.2 ResolveExport (sec-resolveexport)
LinkGraph.ResolveBindings(mut self, env: mut Env): word.Value {
    for i in 0..self.aliases.Len() {
        alias := self.aliases.Items()[i]
        if !alias.star && !alias.namespace {
            source := self.edges.Items()[alias.edge].target
            st := self.ReadHostBinding(env, source, alias.incoming)
            if word.IsSentinel(st) { return st }
        }
    }
    var changed := true
    for changed {
        changed = false
        var i := self.aliases.Len()
        for i != 0 {
            i -= 1
            alias := self.aliases.Items()[i]
            added := self.Propagate(&*env, alias) else {
                return Fault(env, OutOfMemory)
            }
            changed = changed || added
        }
    }
    for entry in self.bindings.Items() {
        if entry.explicit && (entry.ambiguous || entry.pin == NoBindingPin) {
            return ThrowIn(env, ErrorKind.SyntaxError, "Re-exported binding is missing or ambiguous")
        }
    }
    for i in 0..self.imports.Len() {
        imp := self.imports.Items()[i]
        source := self.edges.Items()[imp.edge].target
        var pin := self.nodes.Items()[source].namespace_pin
        if !imp.namespace {
            st := self.ReadHostBinding(env, source, imp.incoming)
            if word.IsSentinel(st) { return st }
            key := LinkNameKey(source, imp.incoming)
            pos := self.by_name.Get(&key) else {
                return ThrowIn(env, ErrorKind.SyntaxError, "Requested module does not provide the requested export")
            }
            entry := self.bindings.Items()[*pos]
            if entry.ambiguous {
                return ThrowIn(env, ErrorKind.SyntaxError, "Requested module export is ambiguous")
            }
            pin = entry.pin
        }
        if !BindImport(env, self.nodes.Items()[imp.owner].record, imp.slot, pin) {
            return InternalIn(env)
        }
    }
    return word.Undefined
}

BindImport(env: mut Env, record: u64, slot: u32, pin: u64): bool {
    list := RecordValue(&*env, record, ModSlotCells)
    cells := word.RefIndex(list)
    n := CaptureListLenIn(&*env, cells)
    var h := HeapOf(mut *env.s)
    raw := ReadPinnedFromQueue(&*env.jobs, pin)
    if word.IsObject(raw) && h.ShapeId(word.RefIndex(raw)) == closure.CellLayout {
        return h.StoreValue(cells, closure.CaptureListBytes(n), closure.CaptureListBytes(slot), raw)
    }
    cell_w := closure.LoadCaptureListAt(&h, cells, n, slot)
    return closure.StoreCell(mut h, word.RefIndex(cell_w), raw)
}
