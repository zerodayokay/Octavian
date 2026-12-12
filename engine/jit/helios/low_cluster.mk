// Live cluster & agent feedback adapters for Helios O1/O2 lowering (`O12A`, `12 5.1`, `12 5.7`, `12 6.7`, `CT7.7`, `EX8`, `VC7`):
//   - `LowClusterSource` (`impl LowSource + Plain`): reads live `ic.StubTable`, `ic.RayIcCache` (`O09`), `shape.ShapeSpace`,
//     `protector.GlobalCellTable`, host fast descriptors, JS fast-entry targets, `BrandSlot` accessors, `Atomics` feedback,
//     and public interned atom cage indices.
//   - `LiveValidityCells` (`impl ValidityCells + Plain`): reads live realm and cluster `protector.AssumptionTable`s (`CT12.2`).
//   - `ShapePeaLayout` (`impl PeaLayout + Plain`): reads live `shape.ShapeSpace` inline layouts and transitions for O2 PEA (`6.7`).

import helios_ir
import oct_exec.ic
import oct_front.spectrum.ops
import oct_heap.cage
import oct_heap.trusted
import oct_object.cell
import oct_object.elements
import oct_object.protector
import oct_object.realm
import oct_object.shape

/// Host fast-entry binding mapping a call feedback target id to its `LowHostFast` descriptor.
export struct LowHostFastEntry {
    export target: u32
    export desc: LowHostFast
}

/// JS fast-entry binding mapping a non-inlined function target id to its `LowJsFast` descriptor.
export struct LowJsFastEntry {
    export target: u32
    export desc: LowJsFast
}

/// Per-site `BrandSlot` inline accessor entry keyed by `(fn_index, pc)`.
export struct LowBrandSite {
    export fn_index: u32
    export pc: u32
    export accessor: LowBrandAccessor
}

/// Per-site `Atomics` feedback entry keyed by `(fn_index, pc)`.
export struct LowAtomicsSite {
    export fn_index: u32
    export pc: u32
    export info: LowAtomicsInfo
}

/// Public string atom mapping from Lumen `atom_id` to its public cage index (`J5`).
export struct LowPublicAtom {
    export atom_id: u32
    export public_index: u32
}

/// Per-site `SharedArrayBuffer` data-cage feedback entry keyed by `(fn_index, pc)` (`[B-1]`).
export struct LowDataBufferSite {
    export fn_index: u32
    export pc: u32
    export info: LowDataBufferInfo
}

/// Realm VC2/VC3 prototype-chain validity cell guarding `PropKindAddInline` on `(shape_id, key_atom)` (`[B-5]`).
export struct LowProtoCell {
    export shape_id: u32
    export key_atom: u32
    export validity_cell: u32
}

/// Live cluster/agent `LowSource` adapter (`plain view struct` -> satisfies `LowSource + Plain`).
/// All references are immutable `&` views of lock-free/trusted tables, safe for concurrent Helios compiles.
export plain view struct LowClusterSource {
    /// Compiling realm id for cross-realm `RayIcCache` site validation (`[B-5]`).
    export realm_id: u32
    /// Live `StubKindGet` table, or none.
    export stub_get: ?&ic.StubTable
    /// Live `StubKindSet` table, or none.
    export stub_set: ?&ic.StubTable
    /// Live `StubKindHas` table, or none.
    export stub_has: ?&ic.StubTable
    /// Live `StubKindCall` table, or none.
    export stub_call: ?&ic.StubTable
    /// Live per-agent Ray inline-cache table (`O09`), or none.
    export ray_ic: ?&ic.RayIcCache
    /// Live cluster `ShapeSpace`, or none.
    export shapes: ?&shape.ShapeSpace
    /// Live realm `global_dict` cell table (`EX8`), or none.
    export global_dict: ?&protector.GlobalCellTable
    /// Live realm `script_scope` lexical cell table (`EX8`), or none.
    export script_scope: ?&protector.GlobalCellTable
    /// Published host fast-entry descriptors.
    export host_fast: []LowHostFastEntry
    /// Published non-inlined JS fast-entry descriptors.
    export js_fast: []LowJsFastEntry
    /// Site-keyed `BrandSlot` inline accessor descriptors.
    export brand_sites: []LowBrandSite
    /// Site-keyed `Atomics` feedback entries.
    export atomics_sites: []LowAtomicsSite
    /// Public interned string atom cage indices (`J5`).
    export public_atoms: []LowPublicAtom
    /// Site-keyed `SharedArrayBuffer` / unshared `ArrayBuffer` descriptors for TypedArray keyed ops (`[B-1]`).
    export data_buffer_sites: []LowDataBufferSite
    /// Realm VC2/VC3 prototype-chain validity cells guarding `PropKindAddInline` (`[B-5]`).
    export proto_cells: []LowProtoCell
    /// Verified child closure inline-capture descriptors for `Op.CreateClosure` promotion.
    export closures: []LowClosureDesc
    /// Tiny pure Wasm-IR leaf bodies keyed by `(fn_index, pc)` for inline Helios IR lowering.
    export wasm_inlines: []LowWasmInlineSite
    /// The function index of the cluster's native 0 (`runtime.NativeTable.Index(0)`), or `LowNoOrdinal`.
    export native_base: u32
    /// Interned name and installed function for the intrinsic length getter.
    export length_atom: u32
    export view_length_fn: u32
}

const EmptyHostFast: []LowHostFastEntry = []
const EmptyJsFast: []LowJsFastEntry = []
const EmptyBrandSites: []LowBrandSite = []
const EmptyAtomicsSites: []LowAtomicsSite = []
const EmptyPublicAtoms: []LowPublicAtom = []
const EmptyDataBufferSites: []LowDataBufferSite = []
const EmptyProtoCells: []LowProtoCell = []
const EmptyClosures: []LowClosureDesc = []
const EmptyWasmInlines: []LowWasmInlineSite = []

/// Empty `LowClusterSource` with no tables attached (convenience base for selective initialization).
export LowClusterSource.Empty(): LowClusterSource {
    return LowClusterSource(
        realm_id: 0,
        stub_get: none,
        stub_set: none,
        stub_has: none,
        stub_call: none,
        ray_ic: none,
        shapes: none,
        global_dict: none,
        script_scope: none,
        host_fast: EmptyHostFast,
        js_fast: EmptyJsFast,
        brand_sites: EmptyBrandSites,
        atomics_sites: EmptyAtomicsSites,
        public_atoms: EmptyPublicAtoms,
        data_buffer_sites: EmptyDataBufferSites,
        proto_cells: EmptyProtoCells,
        closures: EmptyClosures,
        wasm_inlines: EmptyWasmInlines,
        native_base: LowNoOrdinal,
        length_atom: 0,
        view_length_fn: 0,
    )
}

LowGlobalInfoFromCell(slot: u32, is_scope: bool, c: protector.GlobalPropertyCell): LowGlobalInfo {
    return LowGlobalInfo(
        slot: slot,
        is_scope: is_scope,
        state: c.state,
        writable: (c.attrs & shape.AttrWritable) != 0,
        non_configurable: (c.attrs & shape.AttrConfigurable) == 0,
        validity_cell: c.validity_cell,
        const_val: c.val,
        value_kind: c.value_kind,
        shape_id: c.shape_id,
    )
}

impl LowSource for LowClusterSource {
    Rows(&self, op: ops.Op): ?LowRows {
        return LowRowsFor(op)
    }

    Record(&self, kind: u8, index: u32): ic.StubRecord {
        tbl := match kind {
            ic.StubKindGet { self.stub_get }
            ic.StubKindSet { self.stub_set }
            ic.StubKindHas { self.stub_has }
            ic.StubKindCall { self.stub_call }
            _ { none }
        }
        if t := tbl {
            return t.Record(index)
        }
        return LowGenericRecord(kind)
    }

    Exotic(&self, shape_id: u32): bool {
        if ss := self.shapes {
            rec := ss.GetShape(shape_id)
            if !rec.IsValid() {
                return true
            }
            if rec.instance_type == shape.InstanceSharedStruct || rec.instance_type == shape.InstanceSharedArray {
                return true
            }
            return (rec.flags & shape.ShapeFlagExoticGet) != 0
        }
        // Conservative default when no ShapeSpace is connected (PR4).
        return true
    }

    NativeBase(&self): u32 {
        return self.native_base
    }

    HostFast(&self, target: u32): ?LowHostFast {
        for e in self.host_fast {
            if e.target == target {
                return some(e.desc)
            }
        }
        return none
    }

    HostEntry(&self, entry: u32): ?LowHostFast {
        if entry == LowHostBuiltinDirect {
            // `(callee, this, arg0)`, falling back to `runtime.Call` in the leaf (a full safepoint).
            return some(LowHostFast(
                entry: entry,
                arity: 1,
                values: true,
                flags: helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript,
                arg_guards: 0,
            ))
        }
        if entry == LowHostInt32String {
            // I4: `(callee, this, arg0)` behind the site's `CheckFunction`; allocates, runs no script.
            return some(LowHostFast(
                entry: entry,
                arity: 1,
                values: true,
                flags: helios_ir.CallMayCollect | helios_ir.CallMayThrow,
                arg_guards: 0,
            ))
        }
        if entry == LowHostRegExpDirect {
            return some(LowHostFast(
                entry: entry,
                arity: 1,
                values: true,
                flags: helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript,
                arg_guards: 0,
            ))
        }
        if entry == LowHostWasmDirect {
            return some(LowHostFast(
                entry: entry,
                arity: 4,
                values: true,
                flags: helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript,
                arg_guards: 0,
            ))
        }
        if (entry & LowHostProtoBit) != 0 {
            return some(LowHostFast(
                entry: entry,
                arity: 0,
                values: true,
                flags: helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript,
                arg_guards: 0,
            ))
        }
        if (entry & LowHostCreateClosureBit) != 0 {
            return some(LowHostFast(
                entry: entry,
                arity: 0,
                values: true,
                flags: helios_ir.CallMayCollect | helios_ir.CallMayThrow,
                arg_guards: 0,
            ))
        }
        for e in self.host_fast {
            if e.desc.entry == entry {
                return some(e.desc)
            }
        }
        return none
    }

    RayPropSite(&self, fn_index: u32, pc: u32, key_atom: u32): ?ic.PropIcSite {
        // Sentinel `pc == 0xFFFF_FFFE`: discover unmodified primary-realm `%String.prototype%` shapes for inline
        // `String.prototype.charCodeAt` method loads (`W4B`).
        if pc == 0xFFFF_FFFE && key_atom != 0 {
            if self.realm_id != 1 {
                return none
            }
            ss := self.shapes else { return none }
            meta := LowStringCharCodeAtMeta()
            if !meta.valid {
                return none
            }
            want_proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
            committed := ss.Table().CommittedLen()
            scan_lim := if committed < 8192 { committed } else { u32(8192) }
            var out := ic.EmptyPropIcSite
            out.fn_index = fn_index
            out.pc = pc
            out.key_atom = key_atom
            out.realm_id = self.realm_id
            var found: int = 0
            var sid := trusted.FirstDynamicShapeId
            for sid < scan_lim && found < ic.RayIcPolyMax {
                rec := ss.GetShape(sid)
                if rec.IsValid() && rec.owner == 0 && rec.realm_subspace == 0 &&
                    rec.instance_type == cell.InstanceStringWrapper &&
                    rec.prototype == want_proto &&
                    rec.prop_count == meta.prop_count &&
                    u16(rec.inline_cap) == meta.prop_count &&
                    rec.internal_words == 1 &&
                    // Note: `InstanceStringWrapper` sets `ShapeFlagExoticGet` for integer string indices; `"charCodeAt"`
                    // is a non-index named property so only `ShapeFlagDictionary` disqualifies `%String.prototype%`.
                    (rec.flags & shape.ShapeFlagDictionary) == 0 &&
                    !rec.descriptors.IsNone() {
                    desc := rec.descriptors.At(meta.slot)
                    if shape.DescriptorKey(desc) == key_atom &&
                        (shape.DescriptorAttrs(desc) & shape.AttrAccessor) == 0 &&
                        shape.DescriptorSlot(desc) == meta.slot {
                        var ent := ic.EmptyPropIcEntry
                        ent.kind = ic.PropKindProtoInline
                        ent.shape_id = sid
                        ent.byte_off = Trunc[u32](meta.byte_off)
                        ent.proto_intrinsic = Trunc[u16](realm.IntrinsicIndex(realm.IntrinsicId.StringProto)) +% 1
                        out.entries[found] = ent
                        found += 1
                    }
                }
                sid = sid +% 1
            }
            if found == 0 {
                return none
            }
            out.count = Trunc[u8](found)
            return some(out)
        }
        ric := self.ray_ic else { return none }
        if key_atom == 0 {
            sh := ric.LookupNewObjShape(fn_index, pc, self.realm_id) else { return none }
            ss := self.shapes else { return none }
            rec := ss.GetShape(sh)
            if !rec.IsValid() || rec.instance_type != shape.InstanceOrdinary || rec.prop_count != 0 ||
                (rec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagDictionary)) != 0 {
                return none
            }
            var s := ic.EmptyPropIcSite
            s.fn_index = fn_index
            s.pc = pc
            s.realm_id = self.realm_id
            s.count = 1
            s.entries[0].shape_id = sh
            return some(s)
        }
        if ric.props.Len() == 0 {
            return none
        }
        slot := ic.SiteSlot(fn_index, pc, Trunc[u32](ric.props.Len() - 1))
        if slot < 0 || slot >= ric.props.Len() {
            return none
        }
        var site := ric.props.Items()[slot]
        if site.fn_index != fn_index || site.pc != pc || site.key_atom != key_atom || site.realm_id != self.realm_id || (site.count == 0 && !site.megamorphic) {
            return none
        }
        if site.megamorphic {
            // Recover up to `RayIcPolyMax` settled/hot live own-property shapes from `ric.mega_props` for
            // `(key_atom, realm_id)` so `LowRayProp` can emit inline shape checks with `CallStub(mega)` as a
            // zero-deopt miss tail (critical when slack tracking settles 4 polymorphic shapes past `RayIcPolyMax`).
            // Prefer tight/post-shrink shapes (`inline_cap <= prop_count`) and newest `shape_id` so retired
            // pre-shrink slack shapes never crowd out settled shapes.
            if ric.mega_props.Len() > 0 {
                var scores: [ic.RayIcPolyMax]u64 = [0; ic.RayIcPolyMax]
                var found: int = 0
                for m in ric.mega_props.Items() {
                    if m.shape_id == 0 || m.key_atom != key_atom || m.realm_id != self.realm_id {
                        continue
                    }
                    if m.kind != ic.PropKindOwnInline && m.kind != ic.PropKindOwnOverflow {
                        continue
                    }
                    var dup := false
                    for j in 0..found {
                        if site.entries[j].shape_id == m.shape_id {
                            dup = true
                            break
                        }
                    }
                    if dup {
                        continue
                    }
                    var tight: u64 = 0
                    if ss := self.shapes {
                        rec := ss.GetShape(m.shape_id)
                        if !rec.IsValid() || (rec.flags & shape.ShapeFlagExoticGet) != 0 {
                            continue
                        }
                        if u16(rec.inline_cap) <= rec.prop_count {
                            tight = u64(1) << 32
                        }
                    }
                    score := tight | u64(m.shape_id)
                    var ent := ic.EmptyPropIcEntry
                    ent.shape_id = m.shape_id
                    ent.kind = m.kind
                    ent.writable = m.writable
                    ent.cell_size = m.cell_size
                    ent.byte_off = m.byte_off
                    ent.overflow_idx = m.overflow_idx
                    if found < ic.RayIcPolyMax {
                        site.entries[found] = ent
                        scores[found] = score
                        found += 1
                    } else {
                        var min_idx := 0
                        for j in 1..ic.RayIcPolyMax {
                            if scores[j] < scores[min_idx] {
                                min_idx = j
                            }
                        }
                        if score > scores[min_idx] {
                            site.entries[min_idx] = ent
                            scores[min_idx] = score
                        }
                    }
                }
                site.count = Trunc[u8](found)
            } else {
                site.count = 0
            }
            return some(site)
        }
        // Populate verified intrinsic prototype indices (1-hop and 2-hop intrinsic-to-intrinsic) for direct inline
        // `LoadIntrinsic` + `CheckShape` lowering, and attach `win_byte_off = ic_slot + 1` for arbitrary same-realm
        // user-prototype chains (`Parser.prototype`, class hierarchies, `Object.create(p)`) so `LowRayProp` lowers them
        // to fast guarded `CallFast(LowHostProtoBit | ic_slot)` instead of slow `CallGeneric` (`W4B`).
        if !site.megamorphic {
            if ss := self.shapes {
                cnt := Cast[int](site.count)
                lim := if cnt < ic.RayIcPolyMax { cnt } else { ic.RayIcPolyMax }
                for i in 0..lim {
                    ent := site.entries[i]
                    if (ent.kind == ic.PropKindProtoInline || ent.kind == ic.PropKindProtoOverflow) &&
                        ent.proto_intrinsic == 0 && ent.shape_id != 0 {
                        rec := ss.GetShape(ent.shape_id)
                        if !rec.IsValid() || (rec.flags & shape.ShapeFlagExoticGet) != 0 {
                            continue
                        }
                        if self.realm_id == 1 && rec.realm_subspace == 0 && ent.holder_hops == 1 && ent.proto_shapes[0] != 0 {
                            if intr := realm.DecodeIntrinsicProto(rec.prototype) {
                                site.entries[i].proto_intrinsic = Trunc[u16](realm.IntrinsicIndex(intr)) +% 1
                                continue
                            }
                        } else if self.realm_id == 1 && rec.realm_subspace == 0 && ent.holder_hops == 2 &&
                            ent.proto_shapes[0] != 0 && ent.proto_shapes[1] != 0 {
                            if intr0 := realm.DecodeIntrinsicProto(rec.prototype) {
                                p0 := ss.GetShape(ent.proto_shapes[0])
                                if p0.IsValid() && p0.realm_subspace == 0 && (p0.flags & shape.ShapeFlagExoticGet) == 0 {
                                    if intr1 := realm.DecodeIntrinsicProto(p0.prototype) {
                                        site.entries[i].win_shape_id = u32(realm.IntrinsicIndex(intr0)) +% 1
                                        site.entries[i].proto_intrinsic = Trunc[u16](realm.IntrinsicIndex(intr1)) +% 1
                                        continue
                                    }
                                }
                            }
                        }
                        if ent.holder_hops >= 1 && ent.holder_hops <= u8(ic.MaxRayProtoHops) &&
                            slot >= 0 && slot <= Cast[int](LowHostProtoSlotMask) {
                            var chain_ok := true
                            for h in 0..Cast[int](ent.holder_hops) {
                                psid := ent.proto_shapes[h]
                                if psid == 0 {
                                    chain_ok = false
                                    break
                                }
                                prec := ss.GetShape(psid)
                                if !prec.IsValid() || (prec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagDictionary)) != 0 {
                                    chain_ok = false
                                    break
                                }
                            }
                            if chain_ok {
                                site.entries[i].win_byte_off = Trunc[u32](slot) +% 1
                            }
                        }
                    }
                }
            }
        }
        return some(site)
    }

    RayKeyedSite(&self, fn_index: u32, pc: u32): ?ic.KeyedIcSite {
        ric := self.ray_ic else { return none }
        if ric.keyed.Len() == 0 {
            return none
        }
        // Sentinel `pc == 0xFFFF_FFFF`: collect up to 4 verified `InstanceArray` shapes observed in `fn_index`
        // for fast `arr.length` (`OffArrayLength`) lowering when Ray intentionally skips `PropIcSite`.
        if pc == 0xFFFF_FFFF {
            var out := ic.EmptyKeyedIcSite
            out.fn_index = fn_index
            out.pc = pc
            var found: int = 0
            for ks in ric.keyed.Items() {
                if ks.fn_index != fn_index || ks.megamorphic || ks.count == 0 {
                    continue
                }
                kc := Cast[int](ks.count)
                klim := if kc < ic.RayIcPolyMax { kc } else { ic.RayIcPolyMax }
                for j in 0..klim {
                    ke := ks.entries[j]
                    if !ke.is_array || ke.shape_id == 0 || self.ShapeKind(ke.shape_id) != LowShapeKind.Array || self.Exotic(ke.shape_id) {
                        continue
                    }
                    var dup := false
                    for d in 0..found {
                        if out.entries[d].shape_id == ke.shape_id {
                            dup = true
                            break
                        }
                    }
                    if !dup && found < ic.RayIcPolyMax {
                        out.entries[found] = ke
                        found += 1
                    }
                }
                if found >= ic.RayIcPolyMax {
                    break
                }
            }
            if found == 0 {
                return none
            }
            out.count = Trunc[u8](found)
            return some(out)
        }
        slot := ic.SiteSlot(fn_index, pc, Trunc[u32](ric.keyed.Len() - 1))
        if slot < 0 || slot >= ric.keyed.Len() {
            return none
        }
        site := ric.keyed.Items()[slot]
        if site.fn_index != fn_index || site.pc != pc || (site.count == 0 && !site.megamorphic) {
            return none
        }
        return some(site)
    }

    GlobalInfo(&self, fn_index: u32, pc: u32, key_atom: u32): ?LowGlobalInfo {
        // EX8: top-level lexical bindings in script_scope always shadow global_dict.
        if sc := self.script_scope {
            if found := sc.Lookup(key_atom) {
                return some(LowGlobalInfoFromCell(found.slot, true, found.cell))
            }
        }
        // Check Ray's direct-mapped GlobalIcEntry first for O(1) slot resolution (same realm only, [B-5]).
        if ric := self.ray_ic {
            if ric.globals.Len() > 0 {
                slot := ic.SiteSlot(fn_index, pc, Trunc[u32](ric.globals.Len() - 1))
                if slot >= 0 && slot < ric.globals.Len() {
                    ent := ric.globals.Items()[slot]
                    if ent.valid && ent.fn_index == fn_index && ent.pc == pc && ent.key_atom == key_atom && ent.realm_id == self.realm_id {
                        tbl := if ent.is_scope { self.script_scope } else { self.global_dict }
                        if gt := tbl {
                            if c := gt.ReadAt(ent.cell_slot) {
                                if c.key == key_atom {
                                    return some(LowGlobalInfoFromCell(ent.cell_slot, ent.is_scope, c))
                                }
                            }
                        }
                    }
                }
            }
        }
        if gd := self.global_dict {
            if found := gd.Lookup(key_atom) {
                return some(LowGlobalInfoFromCell(found.slot, false, found.cell))
            }
        }
        return none
    }

    ShapeKind(&self, shape_id: u32): LowShapeKind {
        ss := self.shapes else { return LowShapeKind.Unknown }
        rec := ss.GetShape(shape_id)
        if !rec.IsValid() {
            return LowShapeKind.Unknown
        }
        if rec.instance_type == shape.InstanceSharedStruct {
            return LowShapeKind.SharedStruct
        }
        if rec.instance_type == shape.InstanceSharedArray {
            return LowShapeKind.SharedArray
        }
        if (rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
            return LowShapeKind.TypedArray
        }
        if (rec.flags & shape.ShapeFlagExoticGet) != 0 {
            return LowShapeKind.Exotic
        }
        if rec.instance_type == shape.InstanceFunction {
            return LowShapeKind.Function
        }
        if rec.instance_type == cell.InstanceArray && rec.internal_words == 1 && (rec.flags & shape.ShapeFlagDictionary) == 0 {
            return LowShapeKind.Array
        }
        return LowShapeKind.Ordinary
    }

    ObjectBoilerplateShape(&self, blueprint_shape: u32): ?u32 {
        ss := self.shapes else { return none }
        rec := ss.GetShape(blueprint_shape)
        if !rec.IsValid() || rec.instance_type != shape.InstanceOrdinary {
            return none
        }
        if (rec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagDictionary)) != 0 {
            return none
        }
        return some(blueprint_shape)
    }

    ViewLength(&self, key_atom: u32, entry: &ic.PropIcEntry): ?LowViewLength {
        return IntrinsicViewLength(self, key_atom, entry)
    }

    BrandAccessor(&self, fn_index: u32, pc: u32): ?LowBrandAccessor {
        for s in self.brand_sites {
            if s.fn_index == fn_index && s.pc == pc {
                return some(s.accessor)
            }
        }
        return none
    }

    JsFastTarget(&self, target: u32): ?LowJsFast {
        for e in self.js_fast {
            if e.target == target {
                return some(e.desc)
            }
        }
        return none
    }

    AtomicsFeedback(&self, fn_index: u32, pc: u32): ?LowAtomicsInfo {
        for s in self.atomics_sites {
            if s.fn_index == fn_index && s.pc == pc {
                return some(s.info)
            }
        }
        return none
    }

    PublicAtom(&self, atom_id: u32): ?u32 {
        for a in self.public_atoms {
            if a.atom_id == atom_id {
                return some(a.public_index)
            }
        }
        return none
    }

    DataBufferFeedback(&self, fn_index: u32, pc: u32): ?LowDataBufferInfo {
        for s in self.data_buffer_sites {
            if s.fn_index == fn_index && s.pc == pc {
                return some(s.info)
            }
        }
        return none
    }

    IsSharedArrayBufferShape(&self, shape_id: u32): bool {
        ss := self.shapes else { return false }
        rec := ss.GetShape(shape_id)
        return rec.IsValid() && rec.instance_type == cell.InstanceSharedArrayBuffer
    }

    IsArrayBufferShape(&self, shape_id: u32): bool {
        ss := self.shapes else { return false }
        rec := ss.GetShape(shape_id)
        return rec.IsValid() && rec.instance_type == cell.InstanceArrayBuffer
    }

    ClosureDesc(&self, child_fn_index: u32): ?LowClosureDesc from self {
        for c in self.closures {
            if c.child_fn_index == child_fn_index {
                return some(c)
            }
        }
        return none
    }

    AddInlineProtoCell(&self, shape_id: u32, key_atom: u32): u32 {
        for c in self.proto_cells {
            if c.shape_id == shape_id && c.key_atom == key_atom {
                return c.validity_cell
            }
        }
        return BuildNoCell
    }

    WasmInlineSite(&self, fn_index: u32, pc: u32): ?LowWasmInlineBody {
        for w in self.wasm_inlines {
            if w.fn_index == fn_index && w.pc == pc {
                return some(w.body)
            }
        }
        return none
    }
}

/// Live `ValidityCells` backed by a realm's and cluster's `protector.AssumptionTable`s (`CT12.2`, `O12A`).
export plain view struct LiveValidityCells {
    /// Requesting realm's assumption table (VC6 protectors, VC2/VC3 chain cells, VC7 global cells).
    export realm_cells: ?&protector.AssumptionTable
    /// Cluster-wide assumption table (field feedback, no-subclass, no-debug cells).
    export cluster_cells: ?&protector.AssumptionTable
}

impl ValidityCells for LiveValidityCells {
    Holds(&self, cell: Assumption): bool {
        if cell.cell == BuildNoCell || cell.cell == protector.InvalidCellId {
            return false
        }
        tbl := if cell.cluster { self.cluster_cells } else { self.realm_cells }
        t := tbl else { return false }
        return t.IsValid(cell.cell)
    }
}

/// Live `PeaLayout` backed by `shape.ShapeSpace` so Helios O2 Partial Escape Analysis scalar-replaces ordinary
/// inline objects and tracks shape transitions (`12 6.7`, `S1`, `O12A`).
export plain view struct ShapePeaLayout {
    /// Cluster shape space supplying immutable inline slot layouts and parent transition edges.
    export shapes: &shape.ShapeSpace
}

impl PeaLayout for ShapePeaLayout {
    FieldCount(&self, s: u64): ?int {
        if s > 0xFFFF_FFFF {
            return none
        }
        rec := self.shapes.GetShape(Trunc[u32](s))
        if !rec.IsValid() || rec.instance_type != shape.InstanceOrdinary {
            return none
        }
        if (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagNoTransitions)) != 0 {
            return none
        }
        if int(rec.prop_count) > PeaMaxFields || u32(rec.prop_count) > u32(rec.inline_cap) {
            return none
        }
        return some(int(rec.prop_count))
    }

    FieldOffset(&self, s: u64, i: int): u64 {
        rec := self.shapes.GetShape(Trunc[u32](s))
        return cell.InlineSlotOffset(u32(rec.internal_words), Trunc[u32](i))
    }

    FieldLocs(&self, s: u64, i: int): helios_ir.LocSet {
        off := self.FieldOffset(s, i)
        return helios_ir.LocSet.Field(0, Trunc[u32](off))
    }

    Transition(&self, from: u64, to: u64): bool {
        if from > 0xFFFF_FFFF || to > 0xFFFF_FFFF {
            return false
        }
        rf := self.shapes.GetShape(Trunc[u32](from))
        rt := self.shapes.GetShape(Trunc[u32](to))
        if !rf.IsValid() || !rt.IsValid() || rt.parent != Trunc[u32](from) {
            return false
        }
        return rf.inline_cap == rt.inline_cap && rf.internal_words == rt.internal_words &&
            rf.instance_type == shape.InstanceOrdinary && rt.instance_type == shape.InstanceOrdinary
    }

    ShapeOffset(&self): u64 {
        return cage.OffShapeId
    }

    LengthOffset(&self): u64 {
        return elements.OffStoreLength
    }

    ElementsOffset(&self): u64 {
        return cage.OffElements
    }

    ElementsLocs(&self): helios_ir.LocSet {
        return helios_ir.LocSet.Field(0, Trunc[u32](cage.OffElements))
    }
}
