// Why: mutating or reparenting a prototype must invalidate every dependent prototype-chain validity cell in its subtree without recursion.
// What: ProtoInfoTable (New, InfoOf, Len, CellOf, RegisterIntrinsic, MakePrototype, ChainCell, OnLayoutChange, OnSetPrototype, Release).
// How: maintains each prototype's parent link and doubly linked list of child prototype users so OnSetPrototype checks cycles in O(depth) and OnLayoutChange walks the subtree iteratively.

import oct_platform.vm

/// "No info": the index-plus-one links of ProtoInfo use 0 for none.
const NoInfo: u32 = 0

/// One prototype's info: its chain cell, by stamp (AssumptionTable.Stamp, so a number given
/// out again to another owner never reads as this info's), the unique shape it has now,
/// and its place among the infos of its realm: `parent` is the info of its own `[[Prototype]]`, and its users (the
/// prototypes whose `[[Prototype]]` it is) are a doubly linked list from `first_user`, so a reparent unlinks in O(1)
/// and VC4's walk needs no stack. Links are info indexes plus one.
struct ProtoInfo {
    stamp: u64
    shape_id: u32
    parent: u32
    first_user: u32
    next_sibling: u32
    prev_sibling: u32
}

/// A realm's prototype infos (VC3, VC4, VC5): an object installed as a `[[Prototype]]` has a unique shape
/// (is-prototype-shape, S18), and that shape names its info here. An info follows its object from unique shape to
/// unique shape through OnLayoutChange, which is also where VC4's invalidation runs. Chain cells are realm cells
/// (CT12.4), so the table belongs to one realm and breaks cells through that realm's assumption table and router.
export linear view struct ProtoInfoTable {
    infos: List[ProtoInfo]
    by_shape: Map[u32, u32]
}

/// Creates an empty table in `a`.
export ProtoInfoTable.New(a: &Arena): ProtoInfoTable from a {
    return ProtoInfoTable(infos: List[ProtoInfo].New(a), by_shape: Map[u32, u32].New(a))
}

/// Returns the info index of prototype shape `shape_id`, or none if it names no prototype of this realm.
export ProtoInfoTable.InfoOf(&self, shape_id: u32): ?u32 {
    idx := self.by_shape.Get(&shape_id) else {
        return none
    }
    return some(*idx)
}

/// Returns the number of infos.
export ProtoInfoTable.Len(&self): u32 {
    return Trunc[u32](self.infos.Len())
}

/// Returns the chain cell info `info` holds now, valid or not (InvalidCellId for an index past the table).
export ProtoInfoTable.CellOf(&self, info: u32): u32 {
    if info >= self.Len() {
        return InvalidCellId
    }
    return Trunc[u32](self.infos.Items()[Cast[int](info)].stamp)
}

/// Returns the info of intrinsic prototype number `p` with shape `shape_id`: its chain cell is the fixed
/// `ChainCellBase + p`, the same number in every realm (VC2, VC3). RangeError when that number is not a fixed one.
export ProtoInfoTable.RegisterIntrinsic(mut self, p: u32, shape_id: u32, proto_shape: u32): vm.Error!u32 {
    if p >= DynamicCellBase -% ChainCellBase {
        fail vm.RangeError
    }
    // A fixed cell is never given out again, so its generation, and its stamp's high word, stays 0.
    return try self.Insert(shape_id, u64(ChainCellBase +% p), proto_shape)
}

/// Makes the object of unique prototype shape `shape_id` a prototype (VC3): its info, with a fresh chain cell from
/// `at`, listed as a user of the info of `proto_shape`, the shape of its own `[[Prototype]]` (none when that is null
/// or names no prototype of this realm). Returns the existing info if the shape has one.
export ProtoInfoTable.MakePrototype(
    mut self,
    shape_id: u32,
    proto_shape: u32,
    at: mut AssumptionTable,
): vm.Error!u32 {
    if found := self.InfoOf(shape_id) {
        return found
    }
    cell := try at.AllocCell()
    return try self.Insert(shape_id, at.Stamp(cell), proto_shape)
}

ProtoInfoTable.Insert(mut self, shape_id: u32, stamp: u64, proto_shape: u32): vm.Error!u32 {
    if self.by_shape.Get(&shape_id).IsSome() {
        fail vm.RangeError
    }
    idx := self.Len()
    try self.infos.Push(ProtoInfo(
        stamp: stamp,
        shape_id: shape_id,
        parent: NoInfo,
        first_user: NoInfo,
        next_sibling: NoInfo,
        prev_sibling: NoInfo,
    ))
    try self.by_shape.Set(shape_id, idx)
    if parent := self.InfoOf(proto_shape) {
        self.Link(idx, parent)
    }
    return idx
}

/// Lists `info` first among `parent`'s users.
ProtoInfoTable.Link(mut self, info: u32, parent: u32) {
    head := self.infos.Items()[Cast[int](parent)].first_user
    var me := self.infos.Items()[Cast[int](info)]
    me.parent = parent +% 1
    me.next_sibling = head
    me.prev_sibling = NoInfo
    self.infos.ItemsMut()[Cast[int](info)] = me
    if head != NoInfo {
        self.infos.ItemsMut()[Cast[int](head -% 1)].prev_sibling = info +% 1
    }
    self.infos.ItemsMut()[Cast[int](parent)].first_user = info +% 1
}

/// Takes `info` off its parent's users.
ProtoInfoTable.Unlink(mut self, info: u32) {
    me := self.infos.Items()[Cast[int](info)]
    if me.parent == NoInfo {
        return
    }
    if me.prev_sibling != NoInfo {
        self.infos.ItemsMut()[Cast[int](me.prev_sibling -% 1)].next_sibling = me.next_sibling
    } else {
        self.infos.ItemsMut()[Cast[int](me.parent -% 1)].first_user = me.next_sibling
    }
    if me.next_sibling != NoInfo {
        self.infos.ItemsMut()[Cast[int](me.next_sibling -% 1)].prev_sibling = me.prev_sibling
    }
    var cleared := me
    cleared.parent = NoInfo
    cleared.next_sibling = NoInfo
    cleared.prev_sibling = NoInfo
    self.infos.ItemsMut()[Cast[int](info)] = cleared
}

/// Returns the valid chain cell of prototype shape `shape_id`, the cell VC5's stubs guard and S15's entries are
/// stamped with, re-making it from `at` if VC4 broke it (cells are re-made lazily on the next IC miss). None if the
/// shape names no prototype of this realm. Note: an intrinsic prototype's fixed cell `ChainCellBase + p` is never
/// valid again once broken, so its re-made cell is allocated as a dynamic one.
export ProtoInfoTable.ChainCell(mut self, shape_id: u32, at: mut AssumptionTable): vm.Error!?u32 {
    idx := self.InfoOf(shape_id) else {
        return none
    }
    stamp := self.infos.Items()[Cast[int](idx)].stamp
    if at.IsValidStamp(stamp) {
        return some(Trunc[u32](stamp))
    }
    fresh := try at.AllocCell()
    self.infos.ItemsMut()[Cast[int](idx)].stamp = at.Stamp(fresh)
    return some(fresh)
}

/// VC4: a layout change of the prototype of shape `old_shape` (a transition, an add, a delete, an attribute change,
/// entering or leaving dictionary mode), which now has unique shape `new_shape`. Its info follows it to the new shape,
/// and its chain cell and the chain cell of every prototype below it are broken, setting their dependents' bytes
/// through `router` in this realm (CT12.2, CT12.6). O(size of the subtree), paid by the store. Returns how many cells
/// this call broke; 0 when `old_shape` names no prototype of this realm.
export ProtoInfoTable.OnLayoutChange[R: DepRouter](
    mut self,
    old_shape: u32,
    new_shape: u32,
    at: mut AssumptionTable,
    router: &R,
    current_epoch: u64,
): vm.Error!u32 {
    idx := self.InfoOf(old_shape) else {
        return 0
    }
    try self.Rekey(idx, old_shape, new_shape)
    return self.InvalidateSubtree(idx, at, router, current_epoch)
}

/// VC4 for `[[SetPrototypeOf]]`: as OnLayoutChange, and the info moves under the info of `new_proto_shape`, the shape
/// of the new `[[Prototype]]` (none for null or an object that is no prototype of this realm). RangeError, changing
/// nothing, when the new prototype is the object itself or below it: OrdinarySetPrototypeOf (ECMA-262 10.1.2.1, esid
/// sec-ordinarysetprototypeof, step 8) refuses that cycle before this call, so only a broken caller gets here.
export ProtoInfoTable.OnSetPrototype[R: DepRouter](
    mut self,
    old_shape: u32,
    new_shape: u32,
    new_proto_shape: u32,
    at: mut AssumptionTable,
    router: &R,
    current_epoch: u64,
): vm.Error!u32 {
    idx := self.InfoOf(old_shape) else {
        return 0
    }
    new_parent := self.InfoOf(new_proto_shape)
    if p := new_parent {
        if self.IsAtOrBelow(p, idx) {
            fail vm.RangeError
        }
    }
    broken := try self.OnLayoutChange(old_shape, new_shape, at, router, current_epoch)
    self.Unlink(idx)
    if p := new_parent {
        self.Link(idx, p)
    }
    return broken
}

/// True when `info` is `top` or one of its users, at any depth: a walk up the parents, O(depth).
ProtoInfoTable.IsAtOrBelow(&self, info: u32, top: u32): bool {
    var cur := info +% 1
    for cur != NoInfo {
        if cur -% 1 == top {
            return true
        }
        cur = self.infos.Items()[Cast[int](cur -% 1)].parent
    }
    return false
}

/// Moves info `idx` from `old_shape` to `new_shape`; RangeError, changing nothing, when `new_shape` names another info.
ProtoInfoTable.Rekey(mut self, idx: u32, old_shape: u32, new_shape: u32): vm.Error!void {
    if old_shape == new_shape {
        return
    }
    if self.by_shape.Get(&new_shape).IsSome() {
        fail vm.RangeError
    }
    try self.by_shape.Set(new_shape, idx)
    _ = self.by_shape.Remove(&old_shape)
    self.infos.ItemsMut()[Cast[int](idx)].shape_id = new_shape
}

/// Breaks the chain cell of `root` and of every info below it, in preorder, walking the user lists down and the parent
/// links back up, so the walk needs no stack (CT1.8) and visits each info once.
ProtoInfoTable.InvalidateSubtree[R: DepRouter](&self, root: u32, at: mut AssumptionTable, router: &R, current_epoch: u64): u32 {
    infos := self.infos.Items()
    var broken: u32 = 0
    var cur := root
    for {
        // A stamp that no longer holds names a cell already broken, whose number may since be another owner's.
        stamp := infos[Cast[int](cur)].stamp
        if at.IsValidStamp(stamp) && at.InvalidateCell(Trunc[u32](stamp), router, current_epoch) {
            broken = broken +% 1
        }
        if infos[Cast[int](cur)].first_user != NoInfo {
            cur = infos[Cast[int](cur)].first_user -% 1
            continue
        }
        for cur != root && infos[Cast[int](cur)].next_sibling == NoInfo {
            cur = infos[Cast[int](cur)].parent -% 1
        }
        if cur == root {
            return broken
        }
        cur = infos[Cast[int](cur)].next_sibling -% 1
    }
}

/// Consumes the table; its lists are the arena's.
export ProtoInfoTable.Release(self) {
    ProtoInfoTable(infos, by_shape) := self
    _ = infos
    _ = by_shape
}
