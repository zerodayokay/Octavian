// Why: native class hierarchies need atomic batch registration, DFS brand-range assignment, and layout checks.
// What: Inside.{RegisterNativeClassesWithFlags, RegisterNativeClasses, RegisterNativeClassWithFlags, RegisterNativeClass, SealNativeClassHierarchy}.
// How: computes contiguous DFS BrandRange ids before installing BrandSlot getters/setters and rejects late subclassing after sealing or instance allocation.

import oct_exec.runtime
import oct_heap.word
import oct_object.cell
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_platform.vm

// Validates a `NativeClassDesc` against its parent's slot layout and cell bounds,
// returning the effective `weak_slot_mask` for the class.
ValidateNativeClassDesc(desc: &NativeClassDesc, parent_member_count: u32, parent_weak_mask: u64): vm.Error!u64 {
    if desc.name.Len() == 0 {
        fail vm.RangeError
    }
    if desc.member_count < parent_member_count {
        fail vm.RangeError
    }
    inline_cap := desc.member_count +% 2
    if desc.member_count > u32(shape.MaxInlineCap) || inline_cap > u32(shape.MaxInlineCap) {
        fail vm.RangeError
    }
    expected_size := cell.ObjectCellSize(NativeClassInternalWords, inline_cap)
    var eff_weak := desc.weak_slot_mask | parent_weak_mask
    for bs in desc.brand_slots {
        if bs.member_offset < NativeMemberSlotOffset(0) || (bs.member_offset & 7) != 0 {
            fail vm.RangeError
        }
        if bs.member_offset +% 8 > expected_size || bs.member_offset +% 8 < bs.member_offset {
            fail vm.RangeError
        }
        if bs.slot_index >= desc.member_count || NativeMemberSlotOffset(bs.slot_index) != bs.member_offset {
            fail vm.RangeError
        }
        if bs.is_weak_slot {
            if bs.slot_index >= 64 {
                fail vm.RangeError
            }
            eff_weak = eff_weak | (u64(1) << bs.slot_index)
        }
    }
    if desc.member_count < 64 && (eff_weak >> desc.member_count) != 0 {
        fail vm.RangeError
    }
    return eff_weak
}

// Installs a native class's prototype, constructor, global binding, shape, and registry entry (before `BrandSlot`s).
Inside.InstallNativeClassBody(mut self, desc: &NativeClassDesc, parent_idx: int, eff_weak_mask: u64, is_htmldda: bool): vm.Error!int {
    t := runtime.ReserveTop(mut self.env, 3) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    t.Store(mut *self.env.vs, 0, self.env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto))
    if parent_idx >= 0 {
        pentry := self.classes.classes.Items()[parent_idx]
        pv := runtime.GetPinnedJobRoot(&self.env, pentry.proto_pin)
        if word.IsObject(pv) {
            t.Store(mut *self.env.vs, 0, pv)
        }
    }

    entry_idx := self.classes.classes.Len()
    next_id := Trunc[u32](entry_idx) +% 1
    proto := try NewProtoWithParent(mut self.env, &t, 0)
    t.Store(mut *self.env.vs, 1, proto)

    proto_pin := PinExtBufferTempSlot(mut self.env, &t, 1) else { fail OutOfMemory }
    ctor_fn := desc.ctor else { DefaultNativeClassCtor }
    ctor_dyn_id := self.env.jobs.RegisterDynamicNative(ctor_fn) else { fail OutOfMemory }
    ctor_atom := try Atom(mut self.env, desc.name)
    var ctor_caps: [1]word.Value = [word.BoxInt32(Cast[i32](ctor_dyn_id))]
    ctor_obj := try NewCapturedHostFunction(mut self.env, NativeDynamicHost, ctor_atom, 0, true, &ctor_caps)
    t.Store(mut *self.env.vs, 2, ctor_obj)
    ctor_pin := PinExtBufferTempSlot(mut self.env, &t, 2) else { fail OutOfMemory }

    try DefineOn(mut self.env, t.Load(&*self.env.vs, 2), self.env.names.prototype, t.Load(&*self.env.vs, 1))
    try DefineOn(mut self.env, t.Load(&*self.env.vs, 1), self.env.names.constructor, t.Load(&*self.env.vs, 2))
    try DefineGlobal(mut self.env, ctor_atom, t.Load(&*self.env.vs, 2))

    (shape_id, cell_size) := try BuildNativeClassShape(mut self.env, &t, 1, desc.member_count, is_htmldda)

    var name_bytes: [64]u8 = [0; 64]
    nb := desc.name.AsBytes()
    nlen := if nb.Len() > 64 { 64 } else { nb.Len() }
    for ni in 0..nlen {
        name_bytes[ni] = nb[ni]
    }
    self.classes.classes.Push(RegisteredNativeClass(
        class_id: next_id,
        parent_idx: parent_idx,
        name_bytes: name_bytes,
        name_len: Trunc[u8](nlen),
        brand: BrandRange(min: next_id, max: next_id),
        member_count: desc.member_count,
        weak_slot_mask: eff_weak_mask,
        shape_id: shape_id,
        cell_size: cell_size,
        proto_pin: proto_pin,
        ctor_pin: ctor_pin,
        trace: desc.trace,
        sealed_children: false,
    )) else {
        fail OutOfMemory
    }
    return entry_idx
}

// Installs final-DFS `BrandSlot` accessors and prototype methods onto entry `entry_idx`'s prototype.
Inside.InstallNativeClassMembers(mut self, entry_idx: int, desc: &NativeClassDesc): vm.Error!void {
    assigned := self.classes.classes.Items()[entry_idx]
    t := runtime.ReserveTop(mut self.env, 3) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    t.Store(mut *self.env.vs, 0, runtime.GetPinnedJobRoot(&self.env, assigned.proto_pin))

    for bs in desc.brand_slots {
        prop_atom := try Atom(mut self.env, bs.name)
        var get_w := word.Undefined
        var set_w := word.Undefined
        weak_flag: i32 = if bs.is_weak_slot || (bs.slot_index < 64 && ((assigned.weak_slot_mask & (u64(1) << bs.slot_index)) != 0)) { 1 } else { 0 }
        var bcaps: [4]word.Value = [
            word.BoxInt32(Cast[i32](assigned.brand.min)),
            word.BoxInt32(Cast[i32](assigned.brand.max)),
            word.BoxInt32(Cast[i32](bs.member_offset)),
            word.BoxInt32(weak_flag),
        ]
        if bs.has_getter {
            get_w = try NewCapturedHostFunction(mut self.env, NativeBrandSlotGet, prop_atom, 0, false, &bcaps)
        }
        t.Store(mut *self.env.vs, 1, get_w)
        if bs.has_getter {
            if gpin := PinExtBufferTempSlot(mut self.env, &t, 1) {
                self.classes.slot_fn_pins.Push(SlotFnPin(entry_idx: entry_idx, pin: gpin)) else {}
            }
        }
        if bs.has_setter {
            set_w = try NewCapturedHostFunction(mut self.env, NativeBrandSlotSet, prop_atom, 1, false, &bcaps)
        }
        t.Store(mut *self.env.vs, 2, set_w)
        if bs.has_setter {
            if spin := PinExtBufferTempSlot(mut self.env, &t, 2) {
                self.classes.slot_fn_pins.Push(SlotFnPin(entry_idx: entry_idx, pin: spin)) else {}
            }
        }
        pdesc := runtime.AccessorDescriptor(
            t.Load(&*self.env.vs, 1),
            t.Load(&*self.env.vs, 2),
            shape.AttrEnumerable | shape.AttrConfigurable,
        )
        pobj := word.RefIndex(t.Load(&*self.env.vs, 0))
        pkey := prop.AtomPropertyKey(self.env.s.Cells(), prop_atom)
        if word.IsSentinel(runtime.DefineOwnProperty(mut self.env, pobj, pkey, &pdesc)) {
            fail vm.RangeError
        }
    }

    for m in desc.methods {
        mdyn := self.env.jobs.RegisterDynamicNative(m.native_fn) else { fail OutOfMemory }
        matom := try Atom(mut self.env, m.name)
        var mcaps: [1]word.Value = [word.BoxInt32(Cast[i32](mdyn))]
        mfn := try NewCapturedHostFunction(mut self.env, NativeDynamicHost, matom, m.arity, false, &mcaps)
        try DefineOn(mut self.env, t.Load(&*self.env.vs, 0), matom, mfn)
    }
}

/// Registers a batch of native host classes (`descs`) atomically with optional per-class `is_htmldda` flags (`OCT_CLASS_HTMLDDA`).
export Inside.RegisterNativeClassesWithFlags(mut self, a: &Arena, descs: []NativeClassDesc, htmldda_flags: []bool): vm.Error!List[u32] from a {
    return try self.RegisterNativeClassesCore(a, descs, htmldda_flags)
}

/// Registers a batch of native host classes (`descs`) atomically, validating parents/layouts upfront,
/// computing final DFS `class_id`s ONCE before installing `BrandSlot` accessors or returning IDs.
/// Returns `ids` in the same order as `descs`.
export Inside.RegisterNativeClasses(mut self, a: &Arena, descs: []NativeClassDesc): vm.Error!List[u32] from a {
    var empty_flags: [0]bool = []
    return try self.RegisterNativeClassesCore(a, descs, &empty_flags)
}

/// Registers `descs` like `RegisterNativeClasses`, writing the ids into `out` (same order, `out.Len() >= descs.Len()`)
/// through a scratch sub-arena of the bound `Inside` arena, for embedders that hold no arena of their own.
export Inside.RegisterNativeClassesInto(mut self, descs: []NativeClassDesc, out: mut []u32): vm.Error!void {
    if out.Len() < descs.Len() {
        fail vm.RangeError
    }
    a := self.a
    var sc := try a.Sub()
    defer sc.Free()
    ids := try self.RegisterNativeClasses(&sc, descs)
    for i in 0..ids.Len() {
        out[i] = ids.Items()[i]
    }
}

Inside.RegisterNativeClassesCore(mut self, a: &Arena, descs: []NativeClassDesc, htmldda_flags: []bool): vm.Error!List[u32] from a {
    n := descs.Len()
    var out := List[u32].New(a)
    if n == 0 {
        return out
    }
    var sc := try a.Sub()
    defer sc.Free()
    old_len := self.classes.classes.Len()
    total := old_len + n

    // 1. Validate unique names and resolve parent indices across `existing + descs`.
    parents := sc.Slice[int](total) else { fail OutOfMemory }
    for ei in 0..old_len {
        parents[ei] = self.classes.classes.Items()[ei].parent_idx
    }
    for i in 0..n {
        if descs[i].name.Len() == 0 {
            fail vm.RangeError
        }
        if self.classes.FindIndexByName(descs[i].name) >= 0 {
            fail vm.RangeError
        }
        for k in 0..i {
            if descs[k].name == descs[i].name {
                fail vm.RangeError
            }
        }
        if descs[i].parent_name.Len() == 0 {
            parents[old_len + i] = -1
        } else {
            ex := self.classes.FindIndexByName(descs[i].parent_name)
            if ex >= 0 {
                if self.classes.classes.Items()[ex].sealed_children || self.classes.instances_allocated {
                    fail vm.Unsupported
                }
                parents[old_len + i] = ex
            } else {
                var found: int = -1
                for k in 0..n {
                    if descs[k].name == descs[i].parent_name {
                        found = old_len + k
                        break
                    }
                }
                if found < 0 || found == old_len + i {
                    fail vm.RangeError
                }
                parents[old_len + i] = found
            }
        }
    }

    // 2. Topological sort of `descs` (parents before children) to reject cycles and validate member layouts.
    placed := sc.Slice[bool](n) else { fail OutOfMemory }
    topo := sc.Slice[int](n) else { fail OutOfMemory }
    eff_weaks := sc.Slice[u64](n) else { fail OutOfMemory }
    for i in 0..n {
        placed[i] = false
        topo[i] = 0
        eff_weaks[i] = 0
    }
    var topo_len: int = 0
    for topo_len < n {
        var progressed := false
        for i in 0..n {
            if placed[i] {
                continue
            }
            p := parents[old_len + i]
            if p < old_len || placed[p - old_len] {
                placed[i] = true
                topo[topo_len] = i
                topo_len += 1
                progressed = true
            }
        }
        if !progressed {
            fail vm.RangeError
        }
    }

    for ti in 0..n {
        bi := topo[ti]
        p := parents[old_len + bi]
        var p_members: u32 = 0
        var p_weak: u64 = 0
        if p >= 0 && p < old_len {
            p_members = self.classes.classes.Items()[p].member_count
            p_weak = self.classes.classes.Items()[p].weak_slot_mask
        } else if p >= old_len {
            p_members = descs[p - old_len].member_count
            p_weak = eff_weaks[p - old_len]
        }
        eff_weaks[bi] = try ValidateNativeClassDesc(&descs[bi], p_members, p_weak)
    }

    // 3. Dry-run DFS over `existing + descs` (in topological install order) to guarantee zero existing `class_id` shifts.
    sim_parents := sc.Slice[int](total) else { fail OutOfMemory }
    sim_mins := sc.Slice[u32](total) else { fail OutOfMemory }
    sim_maxs := sc.Slice[u32](total) else { fail OutOfMemory }
    batch_to_slot := sc.Slice[int](n) else { fail OutOfMemory }
    for ei in 0..old_len {
        sim_parents[ei] = parents[ei]
        sim_mins[ei] = 0
        sim_maxs[ei] = 0
    }
    for ti in 0..n {
        batch_to_slot[topo[ti]] = old_len + ti
    }
    for ti in 0..n {
        bi := topo[ti]
        p := parents[old_len + bi]
        sim_parents[old_len + ti] = if p < old_len { p } else { batch_to_slot[p - old_len] }
        sim_mins[old_len + ti] = 0
        sim_maxs[old_len + ti] = 0
    }
    if !ComputeDfsBrands(&sc, sim_parents[..], mut sim_mins[..], mut sim_maxs[..]) {
        fail vm.RangeError
    }
    for ei in 0..old_len {
        if sim_mins[ei] != self.classes.classes.Items()[ei].class_id {
            fail vm.Unsupported
        }
    }

    // 4. Install bodies in topological order, compute final DFS brands ONCE, then install accessors & methods.
    entry_of := sc.Slice[int](n) else { fail OutOfMemory }
    for ti in 0..n {
        bi := topo[ti]
        p := parents[old_len + bi]
        real_p := if p < old_len { p } else { entry_of[p - old_len] }
        dda := bi < htmldda_flags.Len() && htmldda_flags[bi]
        entry_of[bi] = try self.InstallNativeClassBody(&descs[bi], real_p, eff_weaks[bi], dda)
    }
    self.classes.RecomputeBrands(mut self.env)
    for ti in 0..n {
        bi := topo[ti]
        try self.InstallNativeClassMembers(entry_of[bi], &descs[bi])
    }
    for i in 0..n {
        out.Push(self.classes.classes.Items()[entry_of[i]].class_id) else { fail OutOfMemory }
    }
    return out
}

/// Registers a single native host class with optional `is_htmldda` (`OCT_CLASS_HTMLDDA`).
export Inside.RegisterNativeClassWithFlags(mut self, desc: NativeClassDesc, is_htmldda: bool): vm.Error!u32 {
    if self.classes.FindIndexByName(desc.name) >= 0 {
        fail vm.RangeError
    }
    var parent_idx: int = -1
    var p_members: u32 = 0
    var p_weak: u64 = 0
    if desc.parent_name.Len() > 0 {
        parent_idx = self.classes.FindIndexByName(desc.parent_name)
        if parent_idx < 0 {
            fail vm.RangeError
        }
        pentry := self.classes.classes.Items()[parent_idx]
        if pentry.sealed_children || self.classes.instances_allocated {
            fail vm.Unsupported
        }
        if pentry.brand.max < Trunc[u32](self.classes.classes.Len()) {
            // Inserting a child under a non-trailing subtree would shift existing `class_id`s.
            fail vm.Unsupported
        }
        p_members = pentry.member_count
        p_weak = pentry.weak_slot_mask
    }
    eff_weak := try ValidateNativeClassDesc(&desc, p_members, p_weak)
    entry_idx := try self.InstallNativeClassBody(&desc, parent_idx, eff_weak, is_htmldda)
    self.classes.RecomputeBrands(mut self.env)
    try self.InstallNativeClassMembers(entry_idx, &desc)
    return self.classes.classes.Items()[entry_idx].class_id
}

/// Registers a single native host class (`NativeClassDesc`) in this agent's realm.
/// Rejects subclassing a sealed parent, subclassing after any instance allocation, or any insertion that would
/// shift an already-assigned `class_id` (`vm.Unsupported`). Use `RegisterNativeClasses` for multi-branch hierarchies.
export Inside.RegisterNativeClass(mut self, desc: NativeClassDesc): vm.Error!u32 {
    return try self.RegisterNativeClassWithFlags(desc, false)
}

/// Seals the registered native class hierarchy against late subclassing.
export Inside.SealNativeClassHierarchy(mut self) {
    self.classes.SealHierarchy()
}
