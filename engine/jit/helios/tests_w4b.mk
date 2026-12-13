// Focused unit tests for Lane Helios IR lowering:
// 1. `LowStringCharCodeAtMeta` resolves `%String.prototype%.charCodeAt` at compile time from `table.Props`
// 2. `LowEmitCallOp` lowers `%String.prototype%.charCodeAt(i)` to `CheckFunction` + `TagTest` + `Uint32Lt` +
// `CanonicalNaN` OOB arm + `FlagAscii` check + `Op.StringCodeUnit` + `Op.CallJs` fallback
// 3. `LowRayProp` guards immediate user-prototype slots directly and uses
// `CallFast(LowHostEntryBit | LowHostProtoBit | slot)` for unresolved chains.

import helios_ir
import layout
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word
import oct_object.realm

struct W4bLowSource {
    stub: LowStubSource
    proto_site: ic.PropIcSite
    string_proto_site: ic.PropIcSite
}

impl LowSource for W4bLowSource {
    Rows(&self, op: ops.Op): ?LowRows {
        return self.stub.Rows(op)
    }

    Record(&self, kind: u8, index: u32): ic.StubRecord {
        return self.stub.Record(kind, index)
    }

    Exotic(&self, sh: u32): bool {
        if sh == self.proto_site.entries[0].shape_id || sh == self.proto_site.entries[0].proto_shapes[0] ||
            sh == self.string_proto_site.entries[0].proto_shapes[0] {
            return false
        }
        return true
    }

    NativeBase(&self): u32 {
        return LowNoOrdinal
    }

    HostFast(&self, target: u32): ?LowHostFast {
        _ = target
        return none
    }

    HostEntry(&self, entry: u32): ?LowHostFast {
        if (entry & LowHostProtoBit) != 0 {
            return some(LowHostFast(
                entry: entry,
                arity: 1,
                values: true,
                flags: helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript,
                arg_guards: 0,
            ))
        }
        return none
    }

    RayPropSite(&self, fn_index: u32, pc: u32, key_atom: u32): ?ic.PropIcSite {
        if fn_index == self.string_proto_site.fn_index && pc == self.string_proto_site.pc && key_atom == self.string_proto_site.key_atom {
            return some(self.string_proto_site)
        }
        if fn_index == self.proto_site.fn_index && pc == self.proto_site.pc && key_atom == self.proto_site.key_atom {
            return some(self.proto_site)
        }
        return none
    }

    RayKeyedSite(&self, fn_index: u32, pc: u32): ?ic.KeyedIcSite {
        return self.stub.RayKeyedSite(fn_index, pc)
    }

    PackedPushSite(&self): ?ic.PackedPush {
        return none
    }

    GlobalInfo(&self, fn_index: u32, pc: u32, key_atom: u32): ?LowGlobalInfo {
        return self.stub.GlobalInfo(fn_index, pc, key_atom)
    }

    ShapeKind(&self, shape_id: u32): LowShapeKind {
        if shape_id == self.proto_site.entries[0].shape_id || shape_id == self.proto_site.entries[0].proto_shapes[0] {
            return LowShapeKind.Ordinary
        }
        return self.stub.ShapeKind(shape_id)
    }

    ObjectBoilerplateShape(&self, blueprint_shape: u32): ?u32 {
        return self.stub.ObjectBoilerplateShape(blueprint_shape)
    }

    ViewLength(&self, key_atom: u32, entry: &ic.PropIcEntry): ?LowViewLength {
        _ = key_atom
        _ = entry
        return none
    }

    BrandAccessor(&self, fn_index: u32, pc: u32): ?LowBrandAccessor {
        return self.stub.BrandAccessor(fn_index, pc)
    }

    JsFastTarget(&self, target: u32): ?LowJsFast {
        return self.stub.JsFastTarget(target)
    }

    AtomicsFeedback(&self, fn_index: u32, pc: u32): ?LowAtomicsInfo {
        return self.stub.AtomicsFeedback(fn_index, pc)
    }

    PublicAtom(&self, atom_id: u32): ?u32 {
        return self.stub.PublicAtom(atom_id)
    }

    DataBufferFeedback(&self, fn_index: u32, pc: u32): ?LowDataBufferInfo {
        return self.stub.DataBufferFeedback(fn_index, pc)
    }

    IsSharedArrayBufferShape(&self, shape_id: u32): bool {
        return self.stub.IsSharedArrayBufferShape(shape_id)
    }

    IsArrayBufferShape(&self, shape_id: u32): bool {
        return self.stub.IsArrayBufferShape(shape_id)
    }

    ClosureDesc(&self, child_fn_index: u32): ?LowClosureDesc from self {
        return self.stub.ClosureDesc(child_fn_index)
    }

    AddInlineProtoCell(&self, shape_id: u32, key_atom: u32): u32 {
        return self.stub.AddInlineProtoCell(shape_id, key_atom)
    }

    WasmInlineSite(&self, fn_index: u32, pc: u32): ?LowWasmInlineBody {
        return self.stub.WasmInlineSite(fn_index, pc)
    }
}

plain view struct W4bLowering {
    a: &Arena
    src: W4bLowSource
}

impl BuildLowering for W4bLowering {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        var low := LowSpectrum[W4bLowSource].New(self.a, self.src)
        return try low.Lower(b, g, cells, ins)
    }
}

W4bCountOp(g: &helios_ir.Graph, op: helios_ir.Op): int {
    var n := 0
    for i in 0..g.NodeCount() {
        id := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, id) && g.Op(id) == op {
            n += 1
        }
    }
    return n
}

test "W4B: LowStringCharCodeAtMeta uses the generated installer order and LowEmitStringCharCodeAtCall emits guarded StringCodeUnit" (sys: &System) {
    meta := LowStringCharCodeAtMeta()
    Assert(meta.valid)
    Assert(meta.prop_count > 0 && meta.prop_count <= 64)
    Assert(meta.slot < u32(meta.prop_count))
    Assert(meta.byte_off >= 16)
    Assert(meta.fn_index > 0)

    a := sys.arena
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetRegisters(2, 4)
    // r0 = param 0 (string), r1 = param 1 (index)
    // r2 = GetNamed r0, key_atom=42, fb=0 (matches `%String.prototype%.charCodeAt` at pc=0)
    // r3 = Call r2, this=r0, args=[r1], fb=1
    // Return r3
    k_atom := cb.consts.AddAtom(42, "charCodeAt").Must()
    sl0 := cb.AllocSlot(sem.SlotKind.Prop).Must()
    sl1 := cb.AllocSlot(sem.SlotKind.Call).Must()
    get_ops := [lumen.OpReg(2), lumen.OpReg(0), lumen.OpConst(k_atom), lumen.OpSlot(sl0)]
    _ = cb.Emit(ops.Op.GetNamed, &get_ops).Must()
    call_ops := [lumen.OpReg(3), lumen.OpReg(2), lumen.OpReg(0), lumen.OpRegRun(1, 1), lumen.OpSlot(sl1)]
    _ = cb.Emit(ops.Op.Call, &call_ops).Must()
    ret_ops := [lumen.OpReg(3)]
    _ = cb.Emit(ops.Op.Return, &ret_ops).Must()
    rec := cb.Build().Must()

    var sp_site := ic.EmptyPropIcSite
    sp_site.fn_index = 1
    sp_site.pc = 0
    sp_site.key_atom = 42
    sp_site.count = 1
    sp_site.entries[0].kind = ic.PropKindStringProto
    sp_site.entries[0].proto_shapes[0] = 77
    sp_site.entries[0].cell_size = Trunc[u32](meta.byte_off + 8)
    sp_site.entries[0].byte_off = Trunc[u32](meta.byte_off)
    sp_site.entries[0].proto_intrinsic = Trunc[u16](realm.IntrinsicIndex(realm.IntrinsicId.StringProto)) +% 1

    src := W4bLowSource(
        stub: LowStubSource(unused: 0),
        proto_site: ic.EmptyPropIcSite,
        string_proto_site: sp_site,
    )
    var low := W4bLowering(a: a, src: src)
    var profs: [2]SiteProfile = [BuildEmptyProfile(), BuildEmptyProfile()]
    profs[0].types = sem.FbAny
    profs[1].types = sem.FbAny
    input := CompileInput(rec: &rec, profiles: &profs)
    cells := LiveValidityCells(realm_cells: none, cluster_cells: none)
    callees := O12aCallees.Empty()
    var g := helios_ir.Graph.New(a)
    out := HeliosO1BuildRunWithOptions(
        a, mut g, &input, low, &callees, cells,
        helios_ir.Abi.Win64, PipelineLimits.O1(), 1, 0, PipelineOptions.Default(), DefaultStepBudget,
    ).Must()
    Assert(out.IsDone())

    // Expect: LoadIntrinsic(StringProto) + CheckFunction + StringLength + Uint32Lt + StringCodeUnit + CallJs fallback!
    Assert(W4bCountOp(&g, helios_ir.Op.LoadIntrinsic) >= 1)
    Assert(W4bCountOp(&g, helios_ir.Op.CheckFunction) == 1)
    Assert(W4bCountOp(&g, helios_ir.Op.StringLength) == 1)
    Assert(W4bCountOp(&g, helios_ir.Op.Uint32Lt) == 1)
    Assert(W4bCountOp(&g, helios_ir.Op.StringCodeUnit) == 1)
    Assert(W4bCountOp(&g, helios_ir.Op.CallJs) == 1)
    // Verify CanonicalNaN constant emitted for the zero-deopt OOB arm.
    var saw_nan := false
    for i in 0..g.NodeCount() {
        id := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g, id) && g.Op(id) == helios_ir.Op.ConstTagged && g.NodeAt(id).imm == word.CanonicalNaN {
            saw_nan = true
            break
        }
    }
    Assert(saw_nan)
}

test "W4B: guard immediate object prototypes in code and keep the helper for unresolved chains" (sys: &System) {
    a := sys.arena
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb.SetRegisters(1, 2)
    k_atom := cb.consts.AddAtom(99, "nextToken").Must()
    sl0 := cb.AllocSlot(sem.SlotKind.Prop).Must()
    get_ops := [lumen.OpReg(1), lumen.OpReg(0), lumen.OpConst(k_atom), lumen.OpSlot(sl0)]
    get_pc := cb.Emit(ops.Op.GetNamed, &get_ops).Must()
    ret_ops := [lumen.OpReg(1)]
    _ = cb.Emit(ops.Op.Return, &ret_ops).Must()
    rec := cb.Build().Must()

    var up_site := ic.EmptyPropIcSite
    up_site.fn_index = 7
    up_site.pc = get_pc
    up_site.key_atom = 99
    up_site.count = 1
    up_site.entries[0].kind = ic.PropKindProtoInline
    up_site.entries[0].shape_id = 555
    up_site.entries[0].proto_intrinsic = 0
    up_site.entries[0].holder_hops = 1
    up_site.entries[0].proto_shapes[0] = 556
    up_site.entries[0].win_byte_off = 123 +% 1 // ic_slot = 123

    src := W4bLowSource(
        stub: LowStubSource(unused: 0),
        proto_site: up_site,
        string_proto_site: ic.EmptyPropIcSite,
    )
    var low := W4bLowering(a: a, src: src)
    var profs: [1]SiteProfile = [BuildEmptyProfile()]
    profs[0].types = sem.FbAny
    input := CompileInput(rec: &rec, profiles: &profs)
    cells := LiveValidityCells(realm_cells: none, cluster_cells: none)
    callees := O12aCallees.Empty()
    var g := helios_ir.Graph.New(a)
    out := HeliosO1BuildRunWithOptions(
        a, mut g, &input, low, &callees, cells,
        helios_ir.Abi.Win64, PipelineLimits.O1(), 7, 0, PipelineOptions.Default(), DefaultStepBudget,
    ).Must()
    Assert(out.IsDone())

    Assert(W4bCountOp(&g, helios_ir.Op.CallGeneric) == 0)
    var saw_proto_fast := false
    want_imm := LowHostEntryBit | u64(LowHostProtoBit | 123)
    for i in 0..g.NodeCount() {
        id := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g, id) && g.Op(id) == helios_ir.Op.CallFast && g.NodeAt(id).imm == want_imm {
            Assert(g.InputCount(id) == 2)
            saw_proto_fast = true
            break
        }
    }
    Assert(saw_proto_fast)

    // Known immediate object holder, inline or overflow. Check both the
    // original receiver and the current holder before touching a slot.
    for kind in [ic.PropKindProtoInline, ic.PropKindProtoOverflow] {
        up_site.entries[0].object_proto = true
        up_site.entries[0].kind = kind
        up_site.entries[0].cell_size = 32
        up_site.entries[0].byte_off = 24
        known := W4bLowSource(stub: LowStubSource(unused: 0), proto_site: up_site, string_proto_site: ic.EmptyPropIcSite)
        var known_low := W4bLowering(a: a, src: known)
        var direct := helios_ir.Graph.New(a)
        result := HeliosO1BuildRunWithOptions(
            a, mut direct, &input, known_low, &callees, cells,
            helios_ir.Abi.Win64, PipelineLimits.O1(), 7, 0, PipelineOptions.Default(), DefaultStepBudget,
        ).Must()
        Assert(result.IsDone())
        Assert(W4bCountOp(&direct, helios_ir.Op.CallFast) == 0 && W4bCountOp(&direct, helios_ir.Op.CallGeneric) == 0)
        Assert(W4bCountOp(&direct, helios_ir.Op.LoadShapePrototype) == 1)
        Assert(W4bCountOp(&direct, helios_ir.Op.CheckShape) == 2)
        Assert(W4bCountOp(&direct, helios_ir.Op.LoadField) == if kind == ic.PropKindProtoInline { 1 } else { 2 })
    }
}
