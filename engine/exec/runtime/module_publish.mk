// Why: a namespace must keep its identity across a cycle and expose
// only unambiguous exports, ordered by UTF-16 code units.
// What: materialize namespace entries and publish linked records.
// How: sort indices into the binding table using flat atom spans. Write
// references with barriers before any JavaScript can see the namespace.

import oct_heap.word
import oct_object.closure

// Stable bottom-up merge sort. The two buffers live only for the current
// module. Atoms are flat and pinned, so comparisons do not allocate.
SortExportNames(env: &Env, names: []LinkBinding, order: mut []int, temp: mut []int) {
    var width := 1
    n := order.Len()
    for width < n {
        var base := 0
        for base < n {
            mid := if base + width < n { base + width } else { n }
            end := if mid + width < n { mid + width } else { n }
            var left := base
            var right := mid
            for i in base..end {
                if left == mid || (right < end && FlatLess(env, names[order[right]].name, names[order[left]].name) == word.True) {
                    temp[i] = order[right]
                    right += 1
                } else {
                    temp[i] = order[left]
                    left += 1
                }
            }
            base = end
        }
        order.CopyFrom(temp[..])
        width *= 2
    }
}

LinkGraph.PublishNamespace(&self, env: mut Env, node: LinkNode): word.Value {
    if node.first_export == MissingNode {
        return word.Undefined
    }
    var sc := self.a.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    var order := List[int].New(&sc)
    names := self.bindings.Items()
    var i := node.first_export
    for i != MissingNode {
        entry := names[i]
        if !entry.ambiguous {
            order.Push(i) else {
                return Fault(env, OutOfMemory)
            }
        }
        i = entry.next
    }
    count := order.Len()
    if count == 0 {
        return word.Undefined
    }
    if count > 1 {
        temp := sc.Slice[int](count) else {
            return Fault(env, OutOfMemory)
        }
        SortExportNames(&*env, names, order.ItemsMut(), mut temp[..])
    }
    words := count * 2
    empty := sc.Slice[word.Value](words) else {
        return Fault(env, OutOfMemory)
    }
    for j in 0..words {
        empty[j] = word.Undefined
    }
    var h := HeapOf(mut *env.s)
    entries := closure.NewCaptureList(mut h, empty[..]) else err {
        return Fault(env, err)
    }
    bytes := closure.CaptureListBytes(Trunc[u32](words))
    for j in 0..count {
        entry := names[order.Items()[j]]
        key := word.EncodeStringUnchecked(entry.name)
        slot := Trunc[u32](j * 2)
        if !h.StoreValue(entries, bytes, closure.CaptureListBytes(slot), key) ||
            !h.StoreValue(entries, bytes, closure.CaptureListBytes(slot +% 1), ReadPinnedFromQueue(&*env.jobs, entry.pin)) {
            return InternalIn(env)
        }
    }
    ns := ReadPinnedFromQueue(&*env.jobs, node.namespace_pin)
    if !h.StoreRef32(word.RefIndex(ns), ModNsCellBytes, OffModNsEntries, entries) {
        return InternalIn(env)
    }
    return word.Undefined
}

LinkGraph.PublishModules(&self, env: mut Env): word.Value {
    for idx in self.order.Items() {
        st := self.PublishNamespace(env, self.nodes.Items()[idx])
        if word.IsSentinel(st) {
            return st
        }
    }
    for idx in self.order.Items() {
        node := self.nodes.Items()[idx]
        slot := Trunc[u32](node.record)
        for i in node.first_fn..node.end_fn {
            fn_idx := self.made.Items()[i]
            key := RealmCacheKey(self.a, "__mod_", fn_idx) else {
                return Fault(env, OutOfMemory)
            }
            st := InternalRegSetBytes(env, key, word.BoxInt32(Cast[i32](slot)))
            if word.IsSentinel(st) {
                return st
            }
            env.jobs.CacheModRecPin(fn_idx, slot)
        }
    }
    for idx in self.order.Items() {
        node := self.nodes.Items()[idx]
        cycle_root := self.nodes.Items()[node.component].root
        if !StoreModuleState(env, node.record, ModSlotCycleRoot, BoxU64Num(u64(cycle_root))) {
            return InternalIn(env)
        }
        if node.id != 0 {
            key := RealmCacheKey(self.a, "__modid_", node.id) else {
                return Fault(env, OutOfMemory)
            }
            // The same record pin serves namespace and evaluation lookups.
            slot := Trunc[u32](node.record)
            st := InternalRegSetBytes(env, key, word.BoxInt32(Cast[i32](slot)))
            if word.IsSentinel(st) {
                return st
            }
        }
    }
    return word.Undefined
}
