// Why: A call through a collection or RegExp prototype can often avoid a native frame.
// What: Recognize an inline or overflow method load, including the fast arm of a phi.
// How: Use the prototype only as a hint. Each leaf checks the actual callee and receiver
// and falls back to the full call when either has changed.

import helios_ir
import oct_object.cell
import oct_exec.builtins.table
import oct_heap.cage
import oct_object.realm

enum MethodSource {
    Other
    RegExp
    Map
    MapGet
    SetHas
    Set
    WeakMap
    WeakSet
    Promise
}

// Many native calls have no target feedback. Use the installed slot as a
// hint in that case. A dynamically replaced property still has to pass the
// actual closure and receiver checks before any fast path executes.
MethodSlot(id: realm.IntrinsicId, name: str): u64 {
    var slot: u32 = 0
    for row in table.Props {
        if row.holder == id {
            match row.prop.key {
                .Name(name: key) {
                    if key == name { return cell.InlineSlotOffset(0, slot) }
                }
                _ {}
            }
            slot += 1
        }
    }
    return 0
}

const GetSlot: u64 = MethodSlot(realm.IntrinsicId.MapProto, "get") fuel 2_000_000
const HasSlot: u64 = MethodSlot(realm.IntrinsicId.SetProto, "has") fuel 2_000_000

LowMethodSource(g: &helios_ir.Graph, n: helios_ir.NodeId): MethodSource {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return MethodSource.Other
    }
    var cur := n
    for _ in 0..2 {
        if g.Op(cur) != helios_ir.Op.Copy || g.InputCount(cur) != 1 {
            break
        }
        cur = g.Input(cur, 0)
        if cur == helios_ir.NoNode || int(cur) >= g.NodeCount() || g.IsDead(cur) {
            return MethodSource.Other
        }
    }
    if g.Op(cur) != helios_ir.Op.LoadField || g.InputCount(cur) != 1 {
        return MethodSource.Other
    }
    var base := g.Input(cur, 0)
    if base == helios_ir.NoNode || int(base) >= g.NodeCount() || g.IsDead(base) {
        return MethodSource.Other
    }
    if g.Op(base) == helios_ir.Op.LoadField && g.NodeAt(base).imm == cage.OffOverflow && g.InputCount(base) == 1 {
        base = g.Input(base, 0)
        if base == helios_ir.NoNode || int(base) >= g.NodeCount() || g.IsDead(base) {
            return MethodSource.Other
        }
    }
    if g.Op(base) != helios_ir.Op.UnboxIndex || g.InputCount(base) != 1 {
        return MethodSource.Other
    }
    intr := g.Input(base, 0)
    if intr == helios_ir.NoNode || int(intr) >= g.NodeCount() || g.IsDead(intr) {
        return MethodSource.Other
    }
    if g.Op(intr) != helios_ir.Op.LoadIntrinsic { return MethodSource.Other }
    id := g.NodeAt(intr).imm
    if id == u64(realm.IntrinsicIndex(realm.IntrinsicId.RegExpProto)) { return MethodSource.RegExp }
    if id == u64(realm.IntrinsicIndex(realm.IntrinsicId.PromiseProto)) { return MethodSource.Promise }
    if id == u64(realm.IntrinsicIndex(realm.IntrinsicId.MapProto)) {
        return if g.NodeAt(cur).imm == GetSlot { MethodSource.MapGet } else { MethodSource.Map }
    }
    if id == u64(realm.IntrinsicIndex(realm.IntrinsicId.SetProto)) {
        return if g.NodeAt(cur).imm == HasSlot { MethodSource.SetHas } else { MethodSource.Set }
    }
    if id == u64(realm.IntrinsicIndex(realm.IntrinsicId.WeakMapProto)) { return MethodSource.WeakMap }
    if id == u64(realm.IntrinsicIndex(realm.IntrinsicId.WeakSetProto)) { return MethodSource.WeakSet }
    return MethodSource.Other
}

LowCalleeSource(g: &helios_ir.Graph, callee: helios_ir.NodeId): MethodSource {
    if callee != helios_ir.NoNode && int(callee) < g.NodeCount() && !g.IsDead(callee) && g.Op(callee) == helios_ir.Op.Phi {
        for i in 0..g.InputCount(callee) {
            family := LowMethodSource(g, g.Input(callee, i))
            if family != MethodSource.Other { return family }
        }
        return MethodSource.Other
    }
    return LowMethodSource(g, callee)
}
