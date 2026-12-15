// Why: Verifies IC template compilation, `llvm-objdump` disassembly, `TemplateCache` interning/capping, malformed-input refusal, and emulated execution across Win64 and SysV.
// What: Self-contained x86-64 test emulator (`NewEmuMem`, `MountAndRun`) and test suites covering all `StubKind`s, `BrandSlot` range guards, miss-chain linking, `RelocateTemplate`, `TemplateCache`, and Spectre index masking.
// How: Assembles representative stubs for both ABIs, validates `llvm-objdump` output for absence of calls or pinned-register writes, and simulates machine bytes over synthetic cage/shape/realm/stub-table memory.

import layout
import oct_exec.ic
import oct_front.spectrum.sem
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import masm_x64
import std.mem

Op0(op: sem.StepOp, dst: u8): StubOp {
    return StubOp(op: op, dst: dst, argc: 0, args: [RegArg(0); 4])
}

Op1(op: sem.StepOp, dst: u8, a0: StubOpArg): StubOp {
    return StubOp(op: op, dst: dst, argc: 1, args: [a0, RegArg(0), RegArg(0), RegArg(0)])
}

Op2(op: sem.StepOp, dst: u8, a0: StubOpArg, a1: StubOpArg): StubOp {
    return StubOp(op: op, dst: dst, argc: 2, args: [a0, a1, RegArg(0), RegArg(0)])
}

Op3(op: sem.StepOp, dst: u8, a0: StubOpArg, a1: StubOpArg, a2: StubOpArg): StubOp {
    return StubOp(op: op, dst: dst, argc: 3, args: [a0, a1, a2, RegArg(0)])
}

ReadLe32(bs: []u8): i32 {
    u := u32(bs[0]) | (u32(bs[1]) << 8) | (u32(bs[2]) << 16) | (u32(bs[3]) << 24)
    return Trunc[i32](u)
}

ContainsSubstr(haystack: str, needle: str): bool {
    hb := haystack.AsBytes()
    nb := needle.AsBytes()
    if nb.Len() == 0 {
        return true
    }
    if nb.Len() > hb.Len() {
        return false
    }
    limit := hb.Len() - nb.Len() + 1
    for i in 0..limit {
        var match_all := true
        for j in 0..nb.Len() {
            if hb[i + j] != nb[j] {
                match_all = false
                break
            }
        }
        if match_all {
            return true
        }
    }
    return false
}

TrimBytes(bs: []u8): []u8 {
    var lo := 0
    for lo < bs.Len() && (bs[lo] == 32 || bs[lo] == 9 || bs[lo] == 13 || bs[lo] == 10) {
        lo += 1
    }
    var hi := bs.Len()
    for hi > lo && (bs[hi - 1] == 32 || bs[hi - 1] == 9 || bs[hi - 1] == 13 || bs[hi - 1] == 10) {
        hi -= 1
    }
    return bs[lo..hi]
}

BytesEqStr(bs: []u8, lit: str): bool {
    lb := lit.AsBytes()
    if bs.Len() != lb.Len() {
        return false
    }
    for i in 0..bs.Len() {
        if bs[i] != lb[i] {
            return false
        }
    }
    return true
}

BytesHasByte(bs: []u8, b: u8): bool {
    for x in bs {
        if x == b {
            return true
        }
    }
    return false
}

IsPinnedRegBytes(tok: []u8): bool {
    return BytesEqStr(tok, "rbx") || BytesEqStr(tok, "ebx") || BytesEqStr(tok, "bx") || BytesEqStr(tok, "bl") || BytesEqStr(tok, "bh") ||
        BytesEqStr(tok, "rbp") || BytesEqStr(tok, "ebp") || BytesEqStr(tok, "bp") || BytesEqStr(tok, "bpl") ||
        BytesEqStr(tok, "r14") || BytesEqStr(tok, "r14d") || BytesEqStr(tok, "r14w") || BytesEqStr(tok, "r14b") ||
        BytesEqStr(tok, "r15") || BytesEqStr(tok, "r15d") || BytesEqStr(tok, "r15w") || BytesEqStr(tok, "r15b") ||
        BytesEqStr(tok, "rsp") || BytesEqStr(tok, "esp") || BytesEqStr(tok, "sp") || BytesEqStr(tok, "spl")
}

// Checks whether a disassembled instruction modifies a pinned register (writes without `[...]` memory brackets).
InsnModifiesPinnedReg(line: str): bool {
    tb := TrimBytes(line.AsBytes())
    if tb.Len() == 0 {
        return false
    }
    var sp := 0
    for sp < tb.Len() && tb[sp] != 32 && tb[sp] != 9 {
        sp += 1
    }
    mnem := tb[0..sp]
    if BytesEqStr(mnem, "push") || BytesEqStr(mnem, "pop") {
        return true
    }
    // Non-mutating instructions where operand 0 is read-only.
    if BytesEqStr(mnem, "cmp") || BytesEqStr(mnem, "test") || BytesEqStr(mnem, "bt") || BytesEqStr(mnem, "ret") || BytesEqStr(mnem, "nop") {
        return false
    }
    rest := TrimBytes(tb[sp..tb.Len()])
    var comma := 0
    for comma < rest.Len() && rest[comma] != 44 {
        comma += 1
    }
    dst_op := TrimBytes(rest[0..comma])
    if !BytesHasByte(dst_op, 91) && IsPinnedRegBytes(dst_op) {
        return true
    }
    if BytesEqStr(mnem, "xchg") && comma < rest.Len() {
        src_op := TrimBytes(rest[comma + 1..rest.Len()])
        if !BytesHasByte(src_op, 91) && IsPinnedRegBytes(src_op) {
            return true
        }
    }
    return false
}

IccHasObjdump(sys: &System): bool {
    probe: [1]u8 = [0xC3]
    out := masm_x64.Disassemble(sys, &probe, false) else {
        return false
    }
    return out.found
}

VerifyTemplateObjdump(sys: &System, tmpl: &CompiledTemplate): List[str] from sys {
    bytes := tmpl.Bytes()
    if tmpl.code_len <= 0 || tmpl.code_len > bytes.Len() {
        return List[str].New(sys.arena)
    }
    code_only := bytes[0..tmpl.code_len]
    out := masm_x64.Disassemble(sys, code_only, false) else {
        return List[str].New(sys.arena)
    }
    if !out.found {
        return List[str].New(sys.arena)
    }
    if out.text.Len() == 0 {
        return List[str].New(sys.arena)
    }
    insns := masm_x64.Instructions(sys.arena, out.text) else {
        return List[str].New(sys.arena)
    }
    for line in insns.Items() {
        // Leaf IC templates must never emit call/fault/syscall/stack-ops or mutate pinned rbx/rbp/r14/r15/rsp.
        if ContainsSubstr(line, "call") || ContainsSubstr(line, "int3") || ContainsSubstr(line, "ud2") ||
            ContainsSubstr(line, "syscall") || ContainsSubstr(line, "hlt") {
            return List[str].New(sys.arena)
        }
        if InsnModifiesPinnedReg(line) {
            return List[str].New(sys.arena)
        }
    }
    return insns
}

AnyInsnContains(insns: &List[str], sub: str): bool {
    for line in insns.Items() {
        if ContainsSubstr(line, sub) {
            return true
        }
    }
    return false
}

CompileFromOps(a: &Arena, kind: u8, case_id: u16, param_count: u8, ops: []StubOp, abi: IcAbi): IccError!CompiledTemplate from a {
    wire := try EncodeStubOps(a, ops)
    var rec := ic.StubRecord(
        next: ic.GenericStub,
        template: ic.UncompiledTemplate,
        ops: 0,
        case_id: case_id,
        kind: kind,
        op_count: Trunc[u8](ops.Len()),
        param_count: param_count,
        chain_len: 1,
        params: [0; 5],
    )
    for i in 0..int(param_count) {
        rec.params[i] = Cast[u64](0x100 + i)
    }
    return try CompileStub(a, &rec, wire.Items(), abi)
}

test "icc llvm-objdump decode across all StubKind templates on Win64 and SysV" (sys: &System) {
    a := sys.arena
    if !IccHasObjdump(sys) {
        Assert(!masm_x64.ObjdumpRequired(sys))
        return
    }
    abis := [IcAbi.Win64, IcAbi.SysV]

    for abi in abis {
        // 1. StubKindGet: own data slot (GuardObject -> LoadShape -> GuardShape -> LoadSlot -> ReturnVal)
        get_slot_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(0)),
            Op2(sem.StepOp.LoadSlot, 2, RegArg(0), ParamArg(1)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
        ]
        t_get := CompileFromOps(a, ic.StubKindGet, 0, 2, &get_slot_ops, abi).Must()
        ins_get := VerifyTemplateObjdump(sys, &t_get)
        Assert(ins_get.Len() > 0 && t_get.miss_site.IsSome() && AnyInsnContains(&ins_get, "ret"))
        if abi == IcAbi.Win64 {
            Assert(AnyInsnContains(&ins_get, "rcx") && AnyInsnContains(&ins_get, "r13"))
        } else {
            Assert(AnyInsnContains(&ins_get, "rdi") && AnyInsnContains(&ins_get, "r8"))
        }

        // 2. StubKindGet: prototype chain walk (LoadProtoHops + GuardValid + LoadOverflow)
        get_proto_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(0)),
            Op1(sem.StepOp.GuardValid, NoStubReg, ParamArg(1)),
            Op2(sem.StepOp.LoadProtoHops, 2, RegArg(1), ParamArg(2)),
            Op2(sem.StepOp.LoadOverflow, 3, RegArg(2), ParamArg(3)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(3)),
        ]
        t_proto := CompileFromOps(a, ic.StubKindGet, 1, 4, &get_proto_ops, abi).Must()
        ins_proto := VerifyTemplateObjdump(sys, &t_proto)
        Assert(ins_proto.Len() > 0 && t_proto.miss_site.IsSome() && AnyInsnContains(&ins_proto, "ret"))

        // 3. StubKindSet: own slot store + shape transition
        set_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(0)),
            Op3(sem.StepOp.StoreSlot, 2, RegArg(0), ParamArg(1), OperandArg(2)),
            Op2(sem.StepOp.SetShape, NoStubReg, RegArg(0), ParamArg(2)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
        ]
        t_set := CompileFromOps(a, ic.StubKindSet, 2, 3, &set_ops, abi).Must()
        ins_set := VerifyTemplateObjdump(sys, &t_set)
        Assert(ins_set.Len() > 0 && t_set.miss_site.IsSome() && AnyInsnContains(&ins_set, "test") && AnyInsnContains(&ins_set, "ret"))

        // 4. StubKindDefine: add overflow property transition + StoreOverflow
        def_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(0)),
            Op1(sem.StepOp.GuardValid, NoStubReg, ParamArg(1)),
            Op3(sem.StepOp.StoreOverflow, 2, RegArg(0), ParamArg(2), OperandArg(2)),
            Op2(sem.StepOp.SetShape, NoStubReg, RegArg(0), ParamArg(3)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
        ]
        t_def := CompileFromOps(a, ic.StubKindDefine, 3, 4, &def_ops, abi).Must()
        ins_def := VerifyTemplateObjdump(sys, &t_def)
        Assert(ins_def.Len() > 0)

        // 5. StubKindHas: guarded absence check returning FalseVal
        has_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(0)),
            Op1(sem.StepOp.GuardValid, NoStubReg, ParamArg(1)),
            Op0(sem.StepOp.FalseVal, 2),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
        ]
        t_has := CompileFromOps(a, ic.StubKindHas, 4, 2, &has_ops, abi).Must()
        ins_has := VerifyTemplateObjdump(sys, &t_has)
        Assert(ins_has.Len() > 0)

        // 6. StubKindDelete: reset property slot to Undefined and return TrueVal
        del_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(0)),
            Op0(sem.StepOp.Undefined, 2),
            Op3(sem.StepOp.StoreSlot, NoStubReg, RegArg(0), ParamArg(1), RegArg(2)),
            Op2(sem.StepOp.SetShape, NoStubReg, RegArg(0), ParamArg(2)),
            Op0(sem.StepOp.TrueVal, 3),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(3)),
        ]
        t_del := CompileFromOps(a, ic.StubKindDelete, 5, 3, &del_ops, abi).Must()
        ins_del := VerifyTemplateObjdump(sys, &t_del)
        Assert(ins_del.Len() > 0)

        // 7. StubKindCall: known-callee closure + accessor tail jmp to IcCallAccessor
        call_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadCodeIndex, 1, RegArg(0)),
            Op2(sem.StepOp.GuardSame, NoStubReg, RegArg(1), ParamArg(0)),
            Op1(sem.StepOp.CallJs, NoStubReg, OperandArg(0)),
        ]
        t_call := CompileFromOps(a, ic.StubKindCall, 6, 1, &call_ops, abi).Must()
        ins_call := VerifyTemplateObjdump(sys, &t_call)
        Assert(ins_call.Len() > 0 && t_call.chain_site.IsSome() && AnyInsnContains(&ins_call, "jmp") && AnyInsnContains(&ins_call, "r11"))

        // 8. StubKindIterate: dense elements kind check + length
        iter_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(0)),
            Op1(sem.StepOp.GuardValid, NoStubReg, ParamArg(1)),
            Op2(sem.StepOp.GuardElemsKind, NoStubReg, RegArg(0), ParamArg(2)),
            Op1(sem.StepOp.LoadElems, 2, RegArg(0)),
            Op1(sem.StepOp.LoadLength, 3, RegArg(2)),
            Op1(sem.StepOp.BoxInt32, 4, RegArg(3)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(4)),
        ]
        t_iter := CompileFromOps(a, ic.StubKindIterate, 7, 3, &iter_ops, abi).Must()
        ins_iter := VerifyTemplateObjdump(sys, &t_iter)
        Assert(ins_iter.Len() > 0 && t_iter.uses_spills && AnyInsnContains(&ins_iter, "bt"))

        // 9. StubKindGlobal: Intrinsic global object + shape + validity + slot
        glob_ops := [
            Op1(sem.StepOp.Intrinsic, 0, ParamArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(1)),
            Op1(sem.StepOp.GuardValid, NoStubReg, ParamArg(2)),
            Op2(sem.StepOp.LoadSlot, 2, RegArg(0), ParamArg(3)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
        ]
        t_glob := CompileFromOps(a, ic.StubKindGlobal, 8, 4, &glob_ops, abi).Must()
        ins_glob := VerifyTemplateObjdump(sys, &t_glob)
        Assert(ins_glob.Len() > 0 && AnyInsnContains(&ins_glob, "ror"))

        // 10. Generic, Interpret, and Megamorphic stubs
        targets := DefaultIcTargets()
        t_gen := CompileGenericBailout(a, abi, &targets).Must()
        ins_gen := VerifyTemplateObjdump(sys, &t_gen)
        Assert(ins_gen.Len() == 1 && ContainsSubstr(ins_gen.Items()[0], "jmp"))

        t_interp := CompileInterpretBailout(a, abi, &targets).Must()
        ins_interp := VerifyTemplateObjdump(sys, &t_interp)
        Assert(ins_interp.Len() == 1 && ContainsSubstr(ins_interp.Items()[0], "jmp"))
        Assert(t_gen.op_hash != t_interp.op_hash)

        t_mega := CompileMegamorphicProbe(a, ic.StubKindGet, abi, &targets).Must()
        ins_mega := VerifyTemplateObjdump(sys, &t_mega)
        Assert(ins_mega.Len() >= 4 && AnyInsnContains(&ins_mega, "jmp"))

        t_mega_g := CompileMegamorphicProbe(a, ic.StubKindGlobal, abi, &targets).Must()
        ins_mega_g := VerifyTemplateObjdump(sys, &t_mega_g)
        Assert(ins_mega_g.Len() > 0)

        // 11. Uncovered StepOp objdump checks: LoadElem/StoreElem, LoadProtoOf, GuardBool/True/False,
        // GuardDouble/Number, GuardUndefined/Null/Nullish, BoxUint32, MovVal.
        elem_get_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.GuardInt32, 1, OperandArg(1)),
            Op1(sem.StepOp.LoadElems, 2, RegArg(0)),
            Op1(sem.StepOp.LoadLength, 3, RegArg(2)),
            Op2(sem.StepOp.GuardInBounds, 1, RegArg(1), RegArg(3)),
            Op2(sem.StepOp.LoadElem, 4, RegArg(2), RegArg(1)),
            Op1(sem.StepOp.MovVal, 5, RegArg(4)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(5)),
        ]
        t_elem_get := CompileFromOps(a, ic.StubKindGet, 9, 0, &elem_get_ops, abi).Must()
        ins_elem_get := VerifyTemplateObjdump(sys, &t_elem_get)
        Assert(ins_elem_get.Len() > 0 && t_elem_get.uses_spills && AnyInsnContains(&ins_elem_get, "ret"))

        // BoxUint32 emits a miss branch so it must precede StoreElem; place BoxUint32 before StoreElem.
        elem_set_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.GuardInt32, 1, OperandArg(1)),
            Op1(sem.StepOp.LoadElems, 2, RegArg(0)),
            Op1(sem.StepOp.LoadLength, 3, RegArg(2)),
            Op2(sem.StepOp.GuardInBounds, 1, RegArg(1), RegArg(3)),
            Op1(sem.StepOp.BoxUint32, 4, RegArg(3)),
            Op3(sem.StepOp.StoreElem, 5, RegArg(2), RegArg(1), OperandArg(2)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(5)),
        ]
        t_elem_set := CompileFromOps(a, ic.StubKindSet, 10, 0, &elem_set_ops, abi).Must()
        ins_elem_set := VerifyTemplateObjdump(sys, &t_elem_set)
        Assert(ins_elem_set.Len() > 0 && AnyInsnContains(&ins_elem_set, "test") && AnyInsnContains(&ins_elem_set, "ret"))

        misc_ops := [
            Op1(sem.StepOp.GuardBool, 0, OperandArg(0)),
            Op1(sem.StepOp.GuardTrue, NoStubReg, RegArg(0)),
            Op1(sem.StepOp.GuardDouble, NoStubReg, OperandArg(1)),
            Op1(sem.StepOp.GuardNumber, NoStubReg, OperandArg(1)),
            Op1(sem.StepOp.GuardNullish, NoStubReg, OperandArg(2)),
            Op1(sem.StepOp.GuardUndefined, NoStubReg, OperandArg(2)),
            Op1(sem.StepOp.LoadProtoOf, 1, ParamArg(0)),
            Op2(sem.StepOp.LoadSlot, 2, RegArg(1), ParamArg(1)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
        ]
        t_misc := CompileFromOps(a, ic.StubKindGet, 11, 2, &misc_ops, abi).Must()
        Assert(VerifyTemplateObjdump(sys, &t_misc).Len() > 0)

        null_ops := [
            Op1(sem.StepOp.GuardBool, 0, OperandArg(0)),
            Op1(sem.StepOp.GuardFalse, NoStubReg, RegArg(0)),
            Op1(sem.StepOp.GuardNull, NoStubReg, OperandArg(1)),
            Op0(sem.StepOp.Null, 1),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(1)),
        ]
        t_null := CompileFromOps(a, ic.StubKindHas, 12, 0, &null_ops, abi).Must()
        Assert(VerifyTemplateObjdump(sys, &t_null).Len() > 0)
    }
}

test "icc BrandSlot L-328 templates decode GuardBrandRange + LoadMember and barriered StoreMember" (sys: &System) {
    a := sys.arena
    has_objdump := IccHasObjdump(sys)
    if !has_objdump {
        Assert(!masm_x64.ObjdumpRequired(sys))
    }
    for abi in [IcAbi.Win64, IcAbi.SysV] {
        brand_get := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op3(sem.StepOp.GuardBrandRange, NoStubReg, RegArg(1), ParamArg(0), ParamArg(1)),
            Op1(sem.StepOp.GuardValid, NoStubReg, ParamArg(2)),
            Op2(sem.StepOp.LoadMember, 2, RegArg(0), ParamArg(3)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
        ]
        tg := CompileFromOps(a, ic.StubKindGet, 10, 4, &brand_get, abi).Must()
        if has_objdump {
            ins_g := VerifyTemplateObjdump(sys, &tg)
            // Verify 16-bit instance_type zero-extension (`movzx`) and inclusive range check (`jb` / `ja`) + `ret`.
            Assert(ins_g.Len() > 0 && AnyInsnContains(&ins_g, "movzx") && AnyInsnContains(&ins_g, "jb") && AnyInsnContains(&ins_g, "ja") && AnyInsnContains(&ins_g, "ret"))
        } else {
            Assert(tg.code_len > 0)
        }

        brand_set := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op3(sem.StepOp.GuardBrandRange, NoStubReg, RegArg(1), ParamArg(0), ParamArg(1)),
            Op1(sem.StepOp.GuardValid, NoStubReg, ParamArg(2)),
            Op3(sem.StepOp.StoreMember, 2, RegArg(0), ParamArg(3), OperandArg(2)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
        ]
        ts := CompileFromOps(a, ic.StubKindSet, 11, 4, &brand_set, abi).Must()
        if has_objdump {
            ins_s := VerifyTemplateObjdump(sys, &ts)
            // StoreMember includes non-calling SATB barrier check (`test byte ptr [r15 + 0x60]` + `r14`).
            Assert(ins_s.Len() > 0 && AnyInsnContains(&ins_s, "movzx") && AnyInsnContains(&ins_s, "test") && AnyInsnContains(&ins_s, "ret"))
        } else {
            Assert(ts.code_len > 0)
        }
    }
}

test "icc patchable miss-chain linking, RelocateTemplate, and table-chain Abs64Cluster" (sys: &System) {
    a := sys.arena
    ops := [
        Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
        Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
        Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(0)),
        Op2(sem.StepOp.LoadSlot, 2, RegArg(0), ParamArg(1)),
        Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
    ]
    t0 := CompileFromOps(a, ic.StubKindGet, 0, 2, &ops, IcAbi.Win64).Must()
    t1 := CompileFromOps(a, ic.StubKindGet, 1, 2, &ops, IcAbi.Win64).Must()
    t2 := CompileFromOps(a, ic.StubKindGet, 2, 2, &ops, IcAbi.Win64).Must()

    s0 := t0.miss_site.Must()
    s1 := t1.miss_site.Must()
    s2 := t2.miss_site.Must()
    Assert(Cast[int](s0) + 4 <= t0.code_len)
    Assert(Cast[int](s1) + 4 <= t1.code_len)
    Assert(Cast[int](s2) + 4 <= t2.code_len)

    off0: u32 = 0
    off1: u32 = 0x100
    off2: u32 = 0x200
    chunk_len: int = 0x300
    var chunk := List[u8].New(a)
    for _ in 0..chunk_len {
        chunk.Push(0xCC).Must()
    }
    var cb := chunk.ItemsMut()
    for i in 0..t0.Bytes().Len() {
        cb[Cast[int](off0) + i] = t0.Bytes()[i]
    }
    for i in 0..t1.Bytes().Len() {
        cb[Cast[int](off1) + i] = t1.Bytes()[i]
    }
    for i in 0..t2.Bytes().Len() {
        cb[Cast[int](off2) + i] = t2.Bytes()[i]
    }

    base: u64 = 0x1000_0000
    fallback_addr: u64 = base + 0x4000
    offsets: [3]u32 = [off0, off1, off2]
    sites: [3]u32 = [s0, s1, s2]

    LinkStubChain(cb, base, &offsets, &sites, fallback_addr).Must()

    want0 := masm_x64.Rel32(base + u64(off0 + s0), base + u64(off1)).Must()
    want1 := masm_x64.Rel32(base + u64(off1 + s1), base + u64(off2)).Must()
    want2 := masm_x64.Rel32(base + u64(off2 + s2), fallback_addr).Must()

    r0 := chunk.Items()[Cast[int](off0 + s0)..Cast[int](off0 + s0) + 4]
    r1 := chunk.Items()[Cast[int](off1 + s1)..Cast[int](off1 + s1) + 4]
    r2 := chunk.Items()[Cast[int](off2 + s2)..Cast[int](off2 + s2) + 4]
    Assert(ReadLe32(r0) == want0 && ReadLe32(r1) == want1 && ReadLe32(r2) == want2)

    // Verify re-patched tail stub still decodes cleanly with llvm-objdump.
    tail_dis := masm_x64.Disassemble(sys, chunk.Items()[Cast[int](off2)..Cast[int](off2) + t2.code_len], false).Must()
    if tail_dis.found {
        tail_ins := masm_x64.Instructions(a, tail_dis.text).Must()
        Assert(tail_ins.Len() > 0 && AnyInsnContains(&tail_ins, "jmp"))
    } else {
        Assert(!masm_x64.ObjdumpRequired(sys))
    }

    // Test RelocateTemplate with chain_via_table enabled (Abs64Cluster + SharedStub relocs).
    chain_targets := IcTargets(
        miss_stub: DefaultMissStubId,
        interpret_stub: DefaultInterpretStubId,
        accessor_stub: DefaultAccessorStubId,
        chain_via_table: true,
        stub_table_id: DefaultStubTableClusterId,
        stub_table_mask: DefaultStubTableMask,
    )
    t_tbl := CompileStubOps(a, ic.StubKindGet, 0, 2, &ops, IcAbi.SysV, &chain_targets).Must()
    if tail_dis.found {
        ins_tbl := VerifyTemplateObjdump(sys, &t_tbl)
        Assert(ins_tbl.Len() > 0 && t_tbl.Relocs().Len() >= 2)
    } else {
        Assert(t_tbl.code_len > 0 && t_tbl.Relocs().Len() >= 2)
    }

    var reloc_buf := List[u8].New(a)
    for _ in 0..t_tbl.Bytes().Len() {
        reloc_buf.Push(0).Must()
    }
    var targets_vec := List[u64].New(a)
    for r in t_tbl.Relocs() {
        if r.kind == masm_x64.RelocKind.SharedStub {
            targets_vec.Push(base + 0x2000).Must()
        } else {
            targets_vec.Push(0x2000_0000_1234_5678).Must()
        }
    }
    reach := masm_x64.Reach(chunk: base, chunk_len: 0x1_0000, far: false)
    RelocateTemplate(&t_tbl, reloc_buf.ItemsMut(), base, targets_vec.Items(), &reach).Must()
}

test "icc TemplateCache interns identical sequences and enforces 4096 template cap (12-jit 4.5)" (sys: &System) {
    a := sys.arena
    ops := [
        Op1(sem.StepOp.GuardString, 0, OperandArg(0)),
        Op1(sem.StepOp.StrLen16, 1, RegArg(0)),
        Op1(sem.StepOp.BoxInt32, 2, RegArg(1)),
        Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
    ]
    wire_list := EncodeStubOps(a, &ops).Must()
    wire := wire_list.Items()
    var small_cache := TemplateCache.NewWithCap(a, 2)
    r0 := small_cache.Intern(a, IcAbi.Win64, ic.StubKindGet, wire).Must()
    r1 := small_cache.Intern(a, IcAbi.Win64, ic.StubKindGet, wire).Must()
    r2 := small_cache.Intern(a, IcAbi.SysV, ic.StubKindGet, wire).Must()
    r3 := small_cache.Intern(a, IcAbi.Win64, ic.StubKindGlobal, wire).Must()

    Assert(r0.kind == CacheLookupKind.Inserted && r0.template_id == ic.FirstStub)
    Assert(r1.kind == CacheLookupKind.Hit && r1.template_id == r0.template_id)
    Assert(r2.kind == CacheLookupKind.Inserted && r2.template_id == ic.FirstStub + 1)
    Assert(r3.kind == CacheLookupKind.InterpretFallback && small_cache.IsFull())

    full_cache := TemplateCache.New(a)
    Assert(full_cache.Cap() == MaxTemplates && MaxTemplates == 4096)
    Assert(!full_cache.IsFull())
}

IsStubErr(a: &Arena, rec: &ic.StubRecord, ops: []u8, abi: IcAbi, want: IccErrorKind): bool {
    _ = CompileStub(a, rec, ops, abi) else err {
        return err.kind == want
    }
    return false
}

IsOpsErr(a: &Arena, kind: u8, param_count: u8, ops: []StubOp, abi: IcAbi, want: IccErrorKind): bool {
    targets := DefaultIcTargets()
    _ = CompileStubOps(a, kind, 0, param_count, ops, abi, &targets) else err {
        return err.kind == want
    }
    return false
}

test "icc G1 no-panic refusal on malformed StubRecords, ops, X8 violations, and bad patch offsets" (sys: &System) {
    a := sys.arena
    valid_ops := [
        Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
        Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
        Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(0)),
        Op2(sem.StepOp.LoadSlot, 2, RegArg(0), ParamArg(1)),
        Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
    ]
    valid_wire_list := EncodeStubOps(a, &valid_ops).Must()
    valid_wire := valid_wire_list.Items()

    // 1. op_count > MaxStubOps (33 > 32)
    bad_op_count := ic.StubRecord(
        next: ic.GenericStub, template: 0, ops: 0, case_id: 0,
        kind: ic.StubKindGet, op_count: Trunc[u8](ic.MaxStubOps + 1), param_count: 2, chain_len: 1, params: [0; 5],
    )
    Assert(IsStubErr(a, &bad_op_count, valid_wire, IcAbi.Win64, IccErrorKind.InvalidStub))

    // 2. param_count > MaxStubParams (6 > 5)
    bad_param_count := ic.StubRecord(
        next: ic.GenericStub, template: 0, ops: 0, case_id: 0,
        kind: ic.StubKindGet, op_count: 5, param_count: Trunc[u8](ic.MaxStubParams + 1), chain_len: 1, params: [0; 5],
    )
    Assert(IsStubErr(a, &bad_param_count, valid_wire, IcAbi.Win64, IccErrorKind.BadParam))

    // 3. Invalid StubKind (>= StubKindCount)
    bad_kind := ic.StubRecord(
        next: ic.GenericStub, template: 0, ops: 0, case_id: 0,
        kind: Trunc[u8](ic.StubKindCount), op_count: 5, param_count: 2, chain_len: 1, params: [0; 5],
    )
    Assert(IsStubErr(a, &bad_kind, valid_wire, IcAbi.Win64, IccErrorKind.InvalidStub))

    // 4. Zero ops on non-sentinel case_id
    zero_ops := ic.StubRecord(
        next: ic.GenericStub, template: 0, ops: 0, case_id: 0,
        kind: ic.StubKindGet, op_count: 0, param_count: 0, chain_len: 1, params: [0; 5],
    )
    Assert(IsStubErr(a, &zero_ops, valid_wire, IcAbi.Win64, IccErrorKind.InvalidStub))

    // 5. Truncated ops buffer & out-of-bounds offset
    trunc_rec := ic.StubRecord(
        next: ic.GenericStub, template: 0, ops: 0, case_id: 0,
        kind: ic.StubKindGet, op_count: 5, param_count: 2, chain_len: 1, params: [0; 5],
    )
    Assert(IsStubErr(a, &trunc_rec, valid_wire[0..4], IcAbi.Win64, IccErrorKind.InvalidStub))
    oob_rec := ic.StubRecord(
        next: ic.GenericStub, template: 0, ops: 999, case_id: 0,
        kind: ic.StubKindGet, op_count: 5, param_count: 2, chain_len: 1, params: [0; 5],
    )
    Assert(IsStubErr(a, &oob_rec, valid_wire, IcAbi.Win64, IccErrorKind.BadOffset))

    // 6. Invalid StepOp opcode, invalid wire arg tag (0xC0), invalid stub reg (>= 8), out-of-range param
    bad_opcode_bytes: [4]u8 = [0xFE, 0, 1, 0x40]
    one_op_rec := ic.StubRecord(
        next: ic.GenericStub, template: 0, ops: 0, case_id: 0,
        kind: ic.StubKindGet, op_count: 1, param_count: 1, chain_len: 1, params: [0; 5],
    )
    Assert(IsStubErr(a, &one_op_rec, &bad_opcode_bytes, IcAbi.Win64, IccErrorKind.UnsupportedOp))

    guard_obj_list := EncodeStubOps(a, &[Op1(sem.StepOp.GuardObject, 0, OperandArg(0))]).Must()
    guard_obj_wire := guard_obj_list.Items()
    bad_tag_bytes: [4]u8 = [guard_obj_wire[0], 0, 1, 0xC0]
    Assert(IsStubErr(a, &one_op_rec, &bad_tag_bytes, IcAbi.Win64, IccErrorKind.InvalidStub))

    bad_reg_bytes: [4]u8 = [guard_obj_wire[0], 8, 1, 0x40]
    Assert(IsStubErr(a, &one_op_rec, &bad_reg_bytes, IcAbi.Win64, IccErrorKind.BadRegister))

    bad_param_ref := [Op1(sem.StepOp.GuardObject, 0, OperandArg(0)), Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(2))]
    Assert(IsOpsErr(a, ic.StubKindGet, 1, &bad_param_ref, IcAbi.SysV, IccErrorKind.BadParam))

    // 7. Store op inside StubKindGet refused, and guard after side-effect in StubKindSet refused
    store_in_get := [
        Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
        Op3(sem.StepOp.StoreSlot, 1, RegArg(0), ParamArg(0), OperandArg(2)),
    ]
    Assert(IsOpsErr(a, ic.StubKindGet, 1, &store_in_get, IcAbi.Win64, IccErrorKind.InvalidStub))

    guard_after_store := [
        Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
        Op3(sem.StepOp.StoreMember, 1, RegArg(0), ParamArg(0), OperandArg(2)),
        Op1(sem.StepOp.GuardValid, NoStubReg, ParamArg(1)),
    ]
    Assert(IsOpsErr(a, ic.StubKindSet, 2, &guard_after_store, IcAbi.Win64, IccErrorKind.InvalidStub))

    // 8. PatchMissTarget & LinkStubChain bounds and reach refusal without panic
    var tiny: [8]u8 = [0; 8]
    var saw_bad_off := false
    _ = PatchMissTarget(mut tiny, 0x1000, 6, 0x1020) else err {
        Assert(err.kind == IccErrorKind.BadOffset)
        saw_bad_off = true
    }
    Assert(saw_bad_off)
    var saw_reach := false
    _ = PatchMissTarget(mut tiny, 0x1000, 0, 0x2_0000_0000) else err {
        Assert(err.kind == IccErrorKind.ReachOutOfRange)
        saw_reach = true
    }
    Assert(saw_reach)

    // 9. Uninitialized reg read, non-Value return, missing terminator, failable op after effect, bad stub_table_mask
    uninit_reg := [Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(0)), Op1(sem.StepOp.ReturnVal, NoStubReg, OperandArg(0))]
    Assert(IsOpsErr(a, ic.StubKindGet, 1, &uninit_reg, IcAbi.Win64, IccErrorKind.InvalidStub))

    non_val_ret := [Op1(sem.StepOp.GuardObject, 0, OperandArg(0)), Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(0))]
    Assert(IsOpsErr(a, ic.StubKindGet, 0, &non_val_ret, IcAbi.Win64, IccErrorKind.InvalidStub))

    no_term := [Op1(sem.StepOp.GuardObject, 0, OperandArg(0)), Op2(sem.StepOp.LoadSlot, 1, RegArg(0), ParamArg(0))]
    Assert(IsOpsErr(a, ic.StubKindGet, 1, &no_term, IcAbi.Win64, IccErrorKind.InvalidStub))

    failable_after_effect := [
        Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
        Op3(sem.StepOp.StoreSlot, 1, RegArg(0), ParamArg(0), OperandArg(2)),
        Op3(sem.StepOp.StoreSlot, 2, RegArg(0), ParamArg(1), OperandArg(2)),
        Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
    ]
    Assert(IsOpsErr(a, ic.StubKindSet, 2, &failable_after_effect, IcAbi.SysV, IccErrorKind.InvalidStub))

    box_u32_after_effect := [
        Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
        Op1(sem.StepOp.LoadElems, 1, RegArg(0)),
        Op1(sem.StepOp.LoadLength, 2, RegArg(1)),
        Op3(sem.StepOp.StoreSlot, 3, RegArg(0), ParamArg(0), OperandArg(2)),
        Op1(sem.StepOp.BoxUint32, 4, RegArg(2)),
        Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(4)),
    ]
    Assert(IsOpsErr(a, ic.StubKindSet, 1, &box_u32_after_effect, IcAbi.Win64, IccErrorKind.InvalidStub))

    var bad_tbl_targets := DefaultIcTargets()
    bad_tbl_targets.chain_via_table = true
    bad_tbl_targets.stub_table_mask = 6
    var saw_bad_mask := false
    _ = CompileStubOps(a, ic.StubKindGet, 0, 2, &valid_ops, IcAbi.Win64, &bad_tbl_targets) else err {
        Assert(err.kind == IccErrorKind.BadParam)
        saw_bad_mask = true
    }
    Assert(saw_bad_mask)

    // 10. LinkStubChain u32 wraparound, invalid Cache intern inputs, and empty RelocateTemplate
    var link_buf: [64]u8 = [0; 64]
    bad_wrap_offs: [2]u32 = [0xFFFF_FFFC, 32]
    bad_wrap_sites: [2]u32 = [8, 4]
    var saw_wrap := false
    _ = LinkStubChain(mut link_buf, 0x1000, &bad_wrap_offs, &bad_wrap_sites, 0x2000) else err {
        Assert(err.kind == IccErrorKind.BadOffset)
        saw_wrap = true
    }
    Assert(saw_wrap)

    var cache := TemplateCache.New(a)
    var saw_bad_intern := false
    _ = cache.Intern(a, IcAbi.Win64, Trunc[u8](ic.StubKindCount), valid_wire) else err {
        Assert(err.kind == IccErrorKind.InvalidStub)
        saw_bad_intern = true
    }
    Assert(saw_bad_intern)
    var saw_short_intern := false
    var short_w: [2]u8 = [0, 0]
    _ = cache.Intern(a, IcAbi.Win64, ic.StubKindGet, &short_w) else err {
        Assert(err.kind == IccErrorKind.InvalidStub)
        saw_short_intern = true
    }
    Assert(saw_short_intern)

    t_valid := CompileFromOps(a, ic.StubKindGet, 0, 2, &valid_ops, IcAbi.Win64).Must()
    empty_targets: [0]u64 = []
    empty_reach := masm_x64.Reach(chunk: 0x1000, chunk_len: 0x1000, far: false)
    var saw_empty_reloc := false
    var empty_dst: [0]u8 = []
    _ = RelocateTemplate(&t_valid, mut empty_dst, 0x1000, &empty_targets, &empty_reach) else err {
        Assert(err.kind == IccErrorKind.BadOffset)
        saw_empty_reloc = true
    }
    Assert(saw_empty_reloc)
}

// ----- Self-contained x86-64 test emulator verifying executed ICC template bytes -----

const EmuCodeBase: u64 = 0x1000_0000
const EmuMissAddr: u64 = 0x1000_2000
const EmuAccessorAddr: u64 = 0x1000_3000
const EmuChainStubAddr: u64 = 0x1000_4000
const EmuCxBase: u64 = 0x2000_0000
const EmuCageBase: u64 = 0x3000_0000
const EmuShapeBase: u64 = 0x4000_0000
const EmuRealm0Base: u64 = 0x5000_0000
const EmuRealm1Base: u64 = 0x5100_0000
const EmuCellsBase: u64 = 0x6000_0000
const EmuSubspaceBase: u64 = 0x7000_0000
const EmuStubTblBase: u64 = 0x8000_0000
const EmuCodeTblBase: u64 = 0x9000_0000
const EmuFrameBase: u64 = 0xA000_0000
const EmuRbpInit: u64 = EmuFrameBase + 0x100
const EmuRbxInit: u64 = 0xB000_1111_2222_3333
const EmuRspInit: u64 = 0xC000_0000_0000_1000

enum EmuOutcome: u8 {
    Hit
    Miss
    Accessor
    Chain
    Segfault
    Clobbered
    RelocFail
    Unsupported
    Timeout
}

struct EmuMem {
    code: [4096]u8
    cx: [512]u8
    cage: [8192]u8
    shapes: [4096]u8
    realm0: [2048]u8
    realm1: [2048]u8
    cells: [256]u8
    subspaces: [256]u8
    stub_tbl: [2048]u8
    code_tbl: [1024]u8
    frame: [512]u8
    oob: bool
}

NewEmuMem(): EmuMem {
    var m := EmuMem(
        code: [0; 4096],
        cx: [0; 512],
        cage: [0; 8192],
        shapes: [0; 4096],
        realm0: [0; 2048],
        realm1: [0; 2048],
        cells: [0; 256],
        subspaces: [0; 256],
        stub_tbl: [0; 2048],
        code_tbl: [0; 1024],
        frame: [0; 512],
        oob: false,
    )
    m.WriteU64(EmuCxBase + Cast[u64](layout.CxCageBase), EmuCageBase)
    m.WriteU64(EmuCxBase + Cast[u64](layout.CxRealm), EmuRealm0Base)
    m.WriteU64(EmuCxBase + Cast[u64](layout.CxCodeTable), EmuCodeTblBase)
    m.WriteU64(EmuCxBase + Cast[u64](layout.CxShapeTable), EmuShapeBase)
    m.WriteU64(EmuRealm0Base + Cast[u64](layout.RealmSubspaceBase), EmuSubspaceBase)
    m.WriteU64(EmuRealm0Base + Cast[u64](layout.RealmSubspaceMask), 0x1F)
    m.WriteU64(EmuRealm0Base + Cast[u64](layout.RealmCellsBase), EmuCellsBase)
    m.WriteU64(EmuRealm0Base + Cast[u64](layout.RealmCellsMask), 0x3F)
    m.WriteU64(EmuSubspaceBase, EmuRealm0Base)
    m.WriteU64(EmuSubspaceBase + 8, EmuRealm1Base)
    return m
}

EmuMem.ReadU8(&self, addr: u64): ?u8 {
    if addr >= EmuCodeBase && addr < EmuCodeBase + 4096 { return some(self.code[Cast[int](addr - EmuCodeBase)]) }
    if addr >= EmuCxBase && addr < EmuCxBase + 512 { return some(self.cx[Cast[int](addr - EmuCxBase)]) }
    if addr >= EmuCageBase && addr < EmuCageBase + 8192 { return some(self.cage[Cast[int](addr - EmuCageBase)]) }
    if addr >= EmuShapeBase && addr < EmuShapeBase + 4096 { return some(self.shapes[Cast[int](addr - EmuShapeBase)]) }
    if addr >= EmuRealm0Base && addr < EmuRealm0Base + 2048 { return some(self.realm0[Cast[int](addr - EmuRealm0Base)]) }
    if addr >= EmuRealm1Base && addr < EmuRealm1Base + 2048 { return some(self.realm1[Cast[int](addr - EmuRealm1Base)]) }
    if addr >= EmuCellsBase && addr < EmuCellsBase + 256 { return some(self.cells[Cast[int](addr - EmuCellsBase)]) }
    if addr >= EmuSubspaceBase && addr < EmuSubspaceBase + 256 { return some(self.subspaces[Cast[int](addr - EmuSubspaceBase)]) }
    if addr >= EmuStubTblBase && addr < EmuStubTblBase + 2048 { return some(self.stub_tbl[Cast[int](addr - EmuStubTblBase)]) }
    if addr >= EmuCodeTblBase && addr < EmuCodeTblBase + 1024 { return some(self.code_tbl[Cast[int](addr - EmuCodeTblBase)]) }
    if addr >= EmuFrameBase && addr < EmuFrameBase + 512 { return some(self.frame[Cast[int](addr - EmuFrameBase)]) }
    return none
}

EmuMem.WriteByte(mut self, addr: u64, val: u8): bool {
    if addr >= EmuCodeBase && addr < EmuCodeBase + 4096 {
        self.code[Cast[int](addr - EmuCodeBase)] = val
        return true
    }
    if addr >= EmuCxBase && addr < EmuCxBase + 512 {
        self.cx[Cast[int](addr - EmuCxBase)] = val
        return true
    }
    if addr >= EmuCageBase && addr < EmuCageBase + 8192 {
        self.cage[Cast[int](addr - EmuCageBase)] = val
        return true
    }
    if addr >= EmuShapeBase && addr < EmuShapeBase + 4096 {
        self.shapes[Cast[int](addr - EmuShapeBase)] = val
        return true
    }
    if addr >= EmuRealm0Base && addr < EmuRealm0Base + 2048 {
        self.realm0[Cast[int](addr - EmuRealm0Base)] = val
        return true
    }
    if addr >= EmuRealm1Base && addr < EmuRealm1Base + 2048 {
        self.realm1[Cast[int](addr - EmuRealm1Base)] = val
        return true
    }
    if addr >= EmuCellsBase && addr < EmuCellsBase + 256 {
        self.cells[Cast[int](addr - EmuCellsBase)] = val
        return true
    }
    if addr >= EmuSubspaceBase && addr < EmuSubspaceBase + 256 {
        self.subspaces[Cast[int](addr - EmuSubspaceBase)] = val
        return true
    }
    if addr >= EmuStubTblBase && addr < EmuStubTblBase + 2048 {
        self.stub_tbl[Cast[int](addr - EmuStubTblBase)] = val
        return true
    }
    if addr >= EmuCodeTblBase && addr < EmuCodeTblBase + 1024 {
        self.code_tbl[Cast[int](addr - EmuCodeTblBase)] = val
        return true
    }
    if addr >= EmuFrameBase && addr < EmuFrameBase + 512 {
        self.frame[Cast[int](addr - EmuFrameBase)] = val
        return true
    }
    return false
}

EmuMem.ReadN(&self, addr: u64, n: int): ?u64 {
    var acc: u64 = 0
    for i in 0..n {
        b := self.ReadU8(addr +% Cast[u64](i)) else { return none }
        acc |= u64(b) << Cast[u64](i * 8)
    }
    return some(acc)
}

EmuMem.WriteN(mut self, addr: u64, n: int, val: u64): bool {
    for i in 0..n {
        if !self.WriteByte(addr +% Cast[u64](i), Trunc[u8](val >> Cast[u64](i * 8))) {
            return false
        }
    }
    return true
}

EmuMem.WriteU32(mut self, addr: u64, v: u32) {
    if !self.WriteN(addr, 4, u64(v)) {
        self.oob = true
    }
}

EmuMem.WriteU16(mut self, addr: u64, v: u16) {
    if !self.WriteN(addr, 2, u64(v)) {
        self.oob = true
    }
}

EmuMem.WriteU8(mut self, addr: u64, v: u8) {
    if !self.WriteByte(addr, v) {
        self.oob = true
    }
}

EmuMem.WriteU64(mut self, addr: u64, v: u64) {
    if !self.WriteN(addr, 8, v) {
        self.oob = true
    }
}

EmuMem.ReadU64(&self, addr: u64): u64 {
    return self.ReadN(addr, 8) else { 0 }
}

EmuMem.ReadU32(&self, addr: u64): u32 {
    v := self.ReadN(addr, 4) else { return 0 }
    return Trunc[u32](v)
}

EmuMem.SetShapeRec(mut self, shape_idx: u32, inst_type: u16, proto: u64, subspace: u16) {
    base := EmuShapeBase + u64(shape_idx) * 64
    self.WriteU16(base + Cast[u64](mem.OffsetOf[trusted.ShapeRecord]("instance_type")), inst_type)
    self.WriteU64(base + Cast[u64](mem.OffsetOf[trusted.ShapeRecord]("prototype")), proto)
    self.WriteU16(base + Cast[u64](mem.OffsetOf[trusted.ShapeRecord]("realm_subspace")), subspace)
}

EmuMem.WriteStubRec(mut self, stub_idx: u32, rec: &ic.StubRecord): u64 {
    base := EmuStubTblBase + u64(stub_idx) * Cast[u64](ic.StubRecordSize)
    self.WriteU32(base + Cast[u64](layout.StubNext), rec.next)
    self.WriteU32(base + Cast[u64](layout.StubTemplate), rec.template)
    self.WriteU32(base + Cast[u64](layout.StubOps), rec.ops)
    self.WriteU16(base + Cast[u64](layout.StubCaseId), rec.case_id)
    self.WriteU8(base + Cast[u64](layout.StubKind), rec.kind)
    self.WriteU8(base + Cast[u64](layout.StubOpCount), rec.op_count)
    self.WriteU8(base + Cast[u64](layout.StubParamCount), rec.param_count)
    self.WriteU8(base + Cast[u64](layout.StubChainLen), rec.chain_len)
    for i in 0..ic.MaxStubParams {
        self.WriteU64(base + Cast[u64](layout.StubParams) + Cast[u64](i * 8), rec.params[i])
    }
    return base
}

struct EmuRes {
    outcome: EmuOutcome
    rax: u64
    r10: u64
    r11: u64
}

EmuWidthMask(w: int): u64 {
    return match w {
        1 { 0xFF }
        2 { 0xFFFF }
        4 { 0xFFFF_FFFF }
        _ { 0xFFFF_FFFF_FFFF_FFFF }
    }
}

EmuReadReg(regs: &[16]u64, r: int, w: int): u64 {
    return regs[r] & EmuWidthMask(w)
}

EmuWriteReg(regs: mut [16]u64, r: int, w: int, val: u64) {
    if w == 4 {
        regs[r] = u64(Trunc[u32](val))
    } else if w == 8 {
        regs[r] = val
    } else if w == 2 {
        regs[r] = (regs[r] & ~u64(0xFFFF)) | (val & 0xFFFF)
    } else {
        regs[r] = (regs[r] & ~u64(0xFF)) | (val & 0xFF)
    }
}

EmuEvalCond(cc: u8, zf: bool, cf: bool): bool {
    return match cc {
        2 { cf }
        3 { !cf }
        4 { zf }
        5 { !zf }
        6 { cf || zf }
        7 { !cf && !zf }
        _ { false }
    }
}

struct EmuCpu {
    regs: [16]u64
    pc: u64
    zf: bool
    cf: bool
}

EmuCpu.Alu(mut self, op: u8, w: int, a_raw: u64, b_raw: u64): (write: bool, val: u64) {
    mask := EmuWidthMask(w)
    a := a_raw & mask
    b := b_raw & mask
    return match op {
        0 { // add
            res := (a +% b) & mask
            self.cf = res < a
            self.zf = res == 0
            (write: true, val: res)
        }
        1 { // or
            res := (a | b) & mask
            self.cf = false
            self.zf = res == 0
            (write: true, val: res)
        }
        4 { // and
            res := (a & b) & mask
            self.cf = false
            self.zf = res == 0
            (write: true, val: res)
        }
        5 { // sub
            res := (a -% b) & mask
            self.cf = a < b
            self.zf = res == 0
            (write: true, val: res)
        }
        6 { // xor
            res := (a ^ b) & mask
            self.cf = false
            self.zf = res == 0
            (write: true, val: res)
        }
        7 { // cmp
            cmp_res := (a -% b) & mask
            self.cf = a < b
            self.zf = cmp_res == 0
            (write: false, val: a)
        }
        _ { (write: false, val: a) }
    }
}

SignExt32To64(v: u64): u64 {
    s := i64(Trunc[i32](Trunc[u32](v)))
    return Trunc[u64](s)
}

SignExt8To64(v: u64): u64 {
    s := i64(Trunc[i8](Trunc[u8](v)))
    return Trunc[u64](s)
}

EmuCpu.DecodeAddr(
    mut self,
    mem: &EmuMem,
    mod_bits: u8,
    rm_bits: u8,
    rex_x: bool,
    rex_b: bool,
): ?(is_rip_rel: bool, addr: u64) {
    if mod_bits == 0 && rm_bits == 5 {
        d := mem.ReadN(self.pc, 4) else { return none }
        self.pc += 4
        return some((is_rip_rel: true, addr: SignExt32To64(d)))
    }
    var base_val: u64 = 0
    var idx_val: u64 = 0
    var has_base := true
    var mod_eff := mod_bits
    if rm_bits == 4 {
        sib := mem.ReadU8(self.pc) else { return none }
        self.pc += 1
        scale := u64(1) << u64(sib >> 6)
        idx_fld := (sib >> 3) & 7
        base_fld := sib & 7
        if !(idx_fld == 4 && !rex_x) {
            ireg := int(idx_fld) + if rex_x { 8 } else { 0 }
            idx_val = self.regs[ireg] *% scale
        }
        if base_fld == 5 && mod_bits == 0 {
            has_base = false
            mod_eff = 2
        } else {
            breg := int(base_fld) + if rex_b { 8 } else { 0 }
            base_val = self.regs[breg]
        }
    } else {
        breg := int(rm_bits) + if rex_b { 8 } else { 0 }
        base_val = self.regs[breg]
    }
    var disp: u64 = 0
    if mod_eff == 1 {
        d8 := mem.ReadU8(self.pc) else { return none }
        self.pc += 1
        disp = SignExt8To64(u64(d8))
    } else if mod_eff == 2 {
        d32 := mem.ReadN(self.pc, 4) else { return none }
        self.pc += 4
        disp = SignExt32To64(d32)
    }
    ea := (if has_base { base_val } else { u64(0) }) +% idx_val +% disp
    return some((is_rip_rel: false, addr: ea))
}

EmuPinnedOk(cpu: &EmuCpu, stub_addr: u64, allow_r10_write: bool): bool {
    if cpu.regs[3] != EmuRbxInit || cpu.regs[5] != EmuRbpInit ||
        cpu.regs[14] != EmuCageBase || cpu.regs[15] != EmuCxBase || cpu.regs[4] != EmuRspInit {
        return false
    }
    return allow_r10_write || cpu.regs[10] == stub_addr
}

MountAndRun(
    mem: mut EmuMem,
    tmpl: &CompiledTemplate,
    abi: IcAbi,
    stub_addr: u64,
    args: [4]u64,
    allow_r10_write: bool,
): EmuRes {
    if mem.oob || tmpl.code_len <= 0 || tmpl.Bytes().Len() > 2048 {
        return EmuRes(outcome: EmuOutcome.RelocFail, rax: 0, r10: 0, r11: 0)
    }
    for i in 0..tmpl.Bytes().Len() {
        mem.code[i] = tmpl.Bytes()[i]
    }
    var target_addrs: [8]u64 = [0; 8]
    relocs := tmpl.Relocs()
    if relocs.Len() > 8 {
        return EmuRes(outcome: EmuOutcome.RelocFail, rax: 0, r10: 0, r11: 0)
    }
    for i in 0..relocs.Len() {
        r := relocs[i]
        if r.kind == masm_x64.RelocKind.SharedStub {
            target_addrs[i] = if r.arg == DefaultAccessorStubId { EmuAccessorAddr } else { EmuMissAddr }
        } else {
            target_addrs[i] = EmuStubTblBase
        }
    }
    reach := masm_x64.Reach(chunk: EmuCodeBase, chunk_len: 4096, far: false)
    RelocateTemplate(tmpl, mut mem.code[0..tmpl.Bytes().Len()], EmuCodeBase, target_addrs[0..relocs.Len()], &reach) else {
        return EmuRes(outcome: EmuOutcome.RelocFail, rax: 0, r10: 0, r11: 0)
    }

    var cpu := EmuCpu(regs: [0; 16], pc: EmuCodeBase, zf: false, cf: false)
    cpu.regs[3] = EmuRbxInit
    cpu.regs[5] = EmuRbpInit
    cpu.regs[4] = EmuRspInit
    cpu.regs[10] = stub_addr
    cpu.regs[14] = EmuCageBase
    cpu.regs[15] = EmuCxBase
    if abi == IcAbi.Win64 {
        cpu.regs[1] = args[0] // rcx
        cpu.regs[2] = args[1] // rdx
        cpu.regs[8] = args[2] // r8
        cpu.regs[9] = args[3] // r9
    } else {
        cpu.regs[7] = args[0] // rdi
        cpu.regs[6] = args[1] // rsi
        cpu.regs[2] = args[2] // rdx
        cpu.regs[1] = args[3] // rcx
    }

    for _ in 0..1024 {
        if cpu.pc == EmuMissAddr {
            out_m := if EmuPinnedOk(&cpu, stub_addr, allow_r10_write) { EmuOutcome.Miss } else { EmuOutcome.Clobbered }
            return EmuRes(outcome: out_m, rax: cpu.regs[0], r10: cpu.regs[10], r11: cpu.regs[11])
        }
        if cpu.pc == EmuAccessorAddr {
            out_a := if EmuPinnedOk(&cpu, stub_addr, allow_r10_write) { EmuOutcome.Accessor } else { EmuOutcome.Clobbered }
            return EmuRes(outcome: out_a, rax: cpu.regs[0], r10: cpu.regs[10], r11: cpu.regs[11])
        }
        if cpu.pc == EmuChainStubAddr {
            out_c := if EmuPinnedOk(&cpu, stub_addr, true) { EmuOutcome.Chain } else { EmuOutcome.Clobbered }
            return EmuRes(outcome: out_c, rax: cpu.regs[0], r10: cpu.regs[10], r11: cpu.regs[11])
        }

        var op16 := false
        var rex_w := false
        var rex_r := false
        var rex_x := false
        var rex_b := false
        var b := mem.ReadU8(cpu.pc) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: cpu.regs[0], r10: cpu.regs[10], r11: cpu.regs[11]) }
        cpu.pc += 1
        for b == 0x66 || (b >= 0x40 && b <= 0x4F) {
            if b == 0x66 {
                op16 = true
            } else {
                rex_w = (b & 8) != 0
                rex_r = (b & 4) != 0
                rex_x = (b & 2) != 0
                rex_b = (b & 1) != 0
            }
            b = mem.ReadU8(cpu.pc) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: cpu.regs[0], r10: cpu.regs[10], r11: cpu.regs[11]) }
            cpu.pc += 1
        }
        w_default := if rex_w { 8 } else if op16 { 2 } else { 4 }

        if b == 0xC3 {
            out_h := if EmuPinnedOk(&cpu, stub_addr, allow_r10_write) { EmuOutcome.Hit } else { EmuOutcome.Clobbered }
            return EmuRes(outcome: out_h, rax: cpu.regs[0], r10: cpu.regs[10], r11: cpu.regs[11])
        }
        if b == 0xEB {
            d8 := mem.ReadU8(cpu.pc) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            cpu.pc += 1
            cpu.pc = cpu.pc +% SignExt8To64(u64(d8))
            continue
        }
        if b == 0xE9 {
            d32 := mem.ReadN(cpu.pc, 4) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            cpu.pc += 4
            cpu.pc = cpu.pc +% SignExt32To64(d32)
            continue
        }
        if b >= 0x70 && b <= 0x7F {
            d8 := mem.ReadU8(cpu.pc) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            cpu.pc += 1
            if EmuEvalCond(b & 0x0F, cpu.zf, cpu.cf) {
                cpu.pc = cpu.pc +% SignExt8To64(u64(d8))
            }
            continue
        }
        if b >= 0xB8 && b <= 0xBF {
            r := int(b - 0xB8) + if rex_b { 8 } else { 0 }
            imm_len := if rex_w { 8 } else if op16 { 2 } else { 4 }
            imm := mem.ReadN(cpu.pc, imm_len) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            cpu.pc += Cast[u64](imm_len)
            EmuWriteReg(mut cpu.regs, r, w_default, imm)
            continue
        }
        if b >= 0xB0 && b <= 0xB7 {
            r := int(b - 0xB0) + if rex_b { 8 } else { 0 }
            imm := mem.ReadU8(cpu.pc) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            cpu.pc += 1
            EmuWriteReg(mut cpu.regs, r, 1, u64(imm))
            continue
        }
        if b == 0x0F {
            op2 := mem.ReadU8(cpu.pc) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            cpu.pc += 1
            if op2 >= 0x80 && op2 <= 0x8F {
                d32 := mem.ReadN(cpu.pc, 4) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
                cpu.pc += 4
                if EmuEvalCond(op2 & 0x0F, cpu.zf, cpu.cf) {
                    cpu.pc = cpu.pc +% SignExt32To64(d32)
                }
                continue
            }
            modrm := mem.ReadU8(cpu.pc) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            cpu.pc += 1
            mod_b := (modrm >> 6) & 3
            reg_b := int((modrm >> 3) & 7) + if rex_r { 8 } else { 0 }
            rm_b := modrm & 7
            if op2 >= 0x90 && op2 <= 0x9F {
                // setcc r/m8
                val := if EmuEvalCond(op2 & 0x0F, cpu.zf, cpu.cf) { u64(1) } else { u64(0) }
                if mod_b == 3 {
                    EmuWriteReg(mut cpu.regs, int(rm_b) + if rex_b { 8 } else { 0 }, 1, val)
                } else {
                    dec := cpu.DecodeAddr(&*mem, mod_b, rm_b, rex_x, rex_b) else {
                        return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0)
                    }
                    ea := if dec.is_rip_rel { cpu.pc +% dec.addr } else { dec.addr }
                    if !mem.WriteN(ea, 1, val) { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
                }
                continue
            }
            if op2 == 0xB6 || op2 == 0xB7 {
                sw := if op2 == 0xB6 { 1 } else { 2 }
                var src_v: u64 = 0
                if mod_b == 3 {
                    src_v = EmuReadReg(&cpu.regs, int(rm_b) + if rex_b { 8 } else { 0 }, sw)
                } else {
                    dec := cpu.DecodeAddr(&*mem, mod_b, rm_b, rex_x, rex_b) else {
                        return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0)
                    }
                    ea := if dec.is_rip_rel { cpu.pc +% dec.addr } else { dec.addr }
                    src_v = mem.ReadN(ea, sw) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
                }
                EmuWriteReg(mut cpu.regs, reg_b, w_default, src_v)
                continue
            }
            if op2 == 0xA3 {
                // bt r/m, reg
                bit_idx := EmuReadReg(&cpu.regs, reg_b, w_default) & Cast[u64](w_default * 8 - 1)
                var base_v: u64 = 0
                if mod_b == 3 {
                    base_v = EmuReadReg(&cpu.regs, int(rm_b) + if rex_b { 8 } else { 0 }, w_default)
                } else {
                    return EmuRes(outcome: EmuOutcome.Unsupported, rax: 0, r10: 0, r11: 0)
                }
                cpu.cf = ((base_v >> bit_idx) & 1) != 0
                continue
            }
            return EmuRes(outcome: EmuOutcome.Unsupported, rax: u64(op2), r10: 0, r11: 0)
        }

        // Short rax ALU forms (0x04/05..0x3C/3D) and short test (0xA8/A9).
        if (b <= 0x3D && (b & 6) == 4) || b == 0xA8 || b == 0xA9 {
            w := if (b & 1) == 0 { 1 } else { w_default }
            imm_n := if w == 8 { 4 } else { w }
            raw_i := mem.ReadN(cpu.pc, imm_n) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            cpu.pc += Cast[u64](imm_n)
            imm := if w == 8 { SignExt32To64(raw_i) } else { raw_i }
            op := if b >= 0xA8 { u8(4) } else { (b >> 3) & 7 }
            lhs := EmuReadReg(&cpu.regs, 0, w)
            res := cpu.Alu(op, w, lhs, imm)
            if res.write && b < 0xA8 { EmuWriteReg(mut cpu.regs, 0, w, res.val) }
            continue
        }

        // Remaining forms take ModRM byte.
        modrm := mem.ReadU8(cpu.pc) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
        cpu.pc += 1
        mod_b := (modrm >> 6) & 3
        reg_fld := (modrm >> 3) & 7
        reg_b := int(reg_fld) + if rex_r { 8 } else { 0 }
        rm_b := modrm & 7
        rm_reg := int(rm_b) + if rex_b { 8 } else { 0 }
        var is_rip := false
        var ea_disp: u64 = 0
        if mod_b != 3 {
            dec := cpu.DecodeAddr(&*mem, mod_b, rm_b, rex_x, rex_b) else {
                return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0)
            }
            is_rip = dec.is_rip_rel
            ea_disp = dec.addr
        }

        // None of lower.mk's RIP-relative forms carry trailing immediates, so cpu.pc already equals next instruction PC.
        ea := if is_rip { cpu.pc +% ea_disp } else { ea_disp }

        if b == 0x8D {
            EmuWriteReg(mut cpu.regs, reg_b, w_default, ea)
            continue
        }
        if b == 0x88 || b == 0x89 || b == 0x8A || b == 0x8B {
            w := if (b & 1) == 0 { 1 } else { w_default }
            is_load := (b & 2) != 0
            if is_load {
                v := if mod_b == 3 { EmuReadReg(&cpu.regs, rm_reg, w) } else {
                    mem.ReadN(ea, w) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
                }
                EmuWriteReg(mut cpu.regs, reg_b, w, v)
            } else {
                v := EmuReadReg(&cpu.regs, reg_b, w)
                if mod_b == 3 {
                    EmuWriteReg(mut cpu.regs, rm_reg, w, v)
                } else {
                    if !mem.WriteN(ea, w, v) { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
                }
            }
            continue
        }
        if b == 0xC6 || b == 0xC7 {
            w := if b == 0xC6 { 1 } else { w_default }
            imm_n := if w == 8 { 4 } else { w }
            raw_i := mem.ReadN(cpu.pc, imm_n) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            cpu.pc += Cast[u64](imm_n)
            v := if w == 8 { SignExt32To64(raw_i) } else { raw_i }
            if mod_b == 3 {
                EmuWriteReg(mut cpu.regs, rm_reg, w, v)
            } else {
                if !mem.WriteN(ea, w, v) { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            }
            continue
        }
        if b == 0x84 || b == 0x85 {
            w := if b == 0x84 { 1 } else { w_default }
            a := if mod_b == 3 { EmuReadReg(&cpu.regs, rm_reg, w) } else {
                mem.ReadN(ea, w) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            }
            rhs := EmuReadReg(&cpu.regs, reg_b, w)
            _ = cpu.Alu(4, w, a, rhs)
            continue
        }
        if b <= 0x3B && (b & 7) <= 3 {
            op := (b >> 3) & 7
            w := if (b & 1) == 0 { 1 } else { w_default }
            to_reg := (b & 2) != 0
            if to_reg {
                lhs := EmuReadReg(&cpu.regs, reg_b, w)
                rhs := if mod_b == 3 { EmuReadReg(&cpu.regs, rm_reg, w) } else {
                    mem.ReadN(ea, w) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
                }
                res := cpu.Alu(op, w, lhs, rhs)
                if res.write { EmuWriteReg(mut cpu.regs, reg_b, w, res.val) }
            } else {
                lhs := if mod_b == 3 { EmuReadReg(&cpu.regs, rm_reg, w) } else {
                    mem.ReadN(ea, w) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
                }
                rhs := EmuReadReg(&cpu.regs, reg_b, w)
                res := cpu.Alu(op, w, lhs, rhs)
                if res.write {
                    if mod_b == 3 { EmuWriteReg(mut cpu.regs, rm_reg, w, res.val) } else {
                        if !mem.WriteN(ea, w, res.val) { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
                    }
                }
            }
            continue
        }
        if b == 0x80 || b == 0x81 || b == 0x83 {
            w := if b == 0x80 { 1 } else { w_default }
            imm_n := if b == 0x83 || w == 1 { 1 } else if w == 2 { 2 } else { 4 }
            raw_i := mem.ReadN(cpu.pc, imm_n) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            cpu.pc += Cast[u64](imm_n)
            imm := if b == 0x83 { SignExt8To64(raw_i) } else if w == 8 { SignExt32To64(raw_i) } else { raw_i }
            lhs := if mod_b == 3 { EmuReadReg(&cpu.regs, rm_reg, w) } else {
                mem.ReadN(ea, w) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            }
            res := cpu.Alu(reg_fld, w, lhs, imm)
            if res.write {
                if mod_b == 3 { EmuWriteReg(mut cpu.regs, rm_reg, w, res.val) } else {
                    if !mem.WriteN(ea, w, res.val) { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
                }
            }
            continue
        }
        if b == 0xC0 || b == 0xC1 || b == 0xD0 || b == 0xD1 {
            w := if (b & 1) == 0 { 1 } else { w_default }
            var cnt: u64 = 1
            if b == 0xC0 || b == 0xC1 {
                c8 := mem.ReadU8(cpu.pc) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
                cpu.pc += 1
                cnt = u64(c8) & Cast[u64](if w == 8 { 63 } else { 31 })
            }
            val := if mod_b == 3 { EmuReadReg(&cpu.regs, rm_reg, w) } else {
                mem.ReadN(ea, w) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            }
            bits := Cast[u64](w * 8)
            var out := val
            if reg_fld == 4 { // shl
                out = (val << cnt) & EmuWidthMask(w)
                if cnt > 0 {
                    cpu.cf = ((val >> (bits - cnt)) & 1) != 0
                    cpu.zf = out == 0
                }
            } else if reg_fld == 5 { // shr
                out = val >> cnt
                if cnt > 0 {
                    cpu.cf = ((val >> (cnt - 1)) & 1) != 0
                    cpu.zf = out == 0
                }
            } else if reg_fld == 1 { // ror
                c_mod := cnt % bits
                if c_mod > 0 {
                    out = ((val >> c_mod) | (val << (bits - c_mod))) & EmuWidthMask(w)
                    cpu.cf = ((out >> (bits - 1)) & 1) != 0
                }
            } else {
                return EmuRes(outcome: EmuOutcome.Unsupported, rax: u64(b), r10: 0, r11: 0)
            }
            if mod_b == 3 { EmuWriteReg(mut cpu.regs, rm_reg, w, out) } else {
                if !mem.WriteN(ea, w, out) { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            }
            continue
        }
        if (b == 0xF6 || b == 0xF7) && reg_fld == 3 {
            // neg r/m
            w := if b == 0xF6 { 1 } else { w_default }
            lhs := if mod_b == 3 { EmuReadReg(&cpu.regs, rm_reg, w) } else {
                mem.ReadN(ea, w) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            }
            mask := EmuWidthMask(w)
            res := (0 -% lhs) & mask
            cpu.cf = (lhs & mask) != 0
            cpu.zf = res == 0
            if mod_b == 3 { EmuWriteReg(mut cpu.regs, rm_reg, w, res) } else {
                if !mem.WriteN(ea, w, res) { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            }
            continue
        }
        if (b == 0xF6 || b == 0xF7) && reg_fld == 0 {
            w := if b == 0xF6 { 1 } else { w_default }
            imm_n := if w == 8 { 4 } else { w }
            raw_i := mem.ReadN(cpu.pc, imm_n) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            cpu.pc += Cast[u64](imm_n)
            imm := if w == 8 { SignExt32To64(raw_i) } else { raw_i }
            lhs := if mod_b == 3 { EmuReadReg(&cpu.regs, rm_reg, w) } else {
                mem.ReadN(ea, w) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            }
            _ = cpu.Alu(4, w, lhs, imm)
            continue
        }
        if (b == 0xFE || b == 0xFF) && reg_fld == 1 {
            w := if b == 0xFE { 1 } else { w_default }
            lhs := if mod_b == 3 { EmuReadReg(&cpu.regs, rm_reg, w) } else {
                mem.ReadN(ea, w) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            }
            res := (lhs -% 1) & EmuWidthMask(w)
            cpu.zf = res == 0
            if mod_b == 3 { EmuWriteReg(mut cpu.regs, rm_reg, w, res) } else {
                if !mem.WriteN(ea, w, res) { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            }
            continue
        }
        if b == 0xFF && reg_fld == 4 {
            target := if mod_b == 3 { EmuReadReg(&cpu.regs, rm_reg, 8) } else {
                mem.ReadN(ea, 8) else { return EmuRes(outcome: EmuOutcome.Segfault, rax: 0, r10: 0, r11: 0) }
            }
            cpu.pc = target
            continue
        }
        return EmuRes(outcome: EmuOutcome.Unsupported, rax: u64(b), r10: 0, r11: 0)
    }
    return EmuRes(outcome: EmuOutcome.Timeout, rax: 0, r10: 0, r11: 0)
}

test "icc executes real Win64 and SysV machine bytes for slots, overflow, elems, barriers, protos, brands, and chains" (sys: &System) {
    a := sys.arena
    for abi in [IcAbi.Win64, IcAbi.SysV] {
        // 1. LoadOverflow & StoreOverflow: verify byte offset directly from OverflowHeaderBytes(16), protecting +8 hash / +12 cap,
        //    and missing cleanly on ov == 0, off < 16, or off > MaxSignedI32.
        ov_get_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(0)),
            Op2(sem.StepOp.LoadOverflow, 1, RegArg(0), ParamArg(1)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(1)),
        ]
        ov_get := CompileFromOps(a, ic.StubKindGet, 20, 2, &ov_get_ops, abi).Must()

        var mem := NewEmuMem()
        // Obj 4 has shape 3 and overflow cell 5; overflow cell 5 keeps hash=0xDEAD_BEEF at +8, cap=2 at +12, slot 0 at +16.
        obj4_addr := EmuCageBase + 4 * 8
        ov8_addr := EmuCageBase + 8 * 8
        mem.WriteU32(obj4_addr + Cast[u64](layout.ObjShapeId), 3)
        mem.WriteU32(obj4_addr + Cast[u64](layout.ObjOverflow), 8)
        mem.WriteU32(ov8_addr + 8, 0xDEAD_BEEF)
        mem.WriteU32(ov8_addr + 12, 2)
        want_ov_val := word.BoxInt32(777)
        mem.WriteU64(ov8_addr + Cast[u64](layout.ObjectHeaderBytes), want_ov_val)

        var rec := ic.StubRecord(
            next: ic.GenericStub, template: 0, ops: 0, case_id: 20,
            kind: ic.StubKindGet, op_count: 4, param_count: 2, chain_len: 1,
            params: [3, Cast[u64](layout.ObjectHeaderBytes), 0, 0, 0],
        )
        var s_addr := mem.WriteStubRec(2, &rec)
        r_ov_hit := MountAndRun(mut mem, &ov_get, abi, s_addr, [word.EncodeObjectUnchecked(4), 0, 0, 0], false)
        Assert(r_ov_hit.outcome == EmuOutcome.Hit && r_ov_hit.rax == want_ov_val)

        // Offset < ObjectHeaderBytes (e.g. 8 = OffOverflowHash) must miss instead of leaking hash/cap!
        rec.params[1] = 8
        s_addr = mem.WriteStubRec(2, &rec)
        Assert(MountAndRun(mut mem, &ov_get, abi, s_addr, [word.EncodeObjectUnchecked(4), 0, 0, 0], false).outcome == EmuOutcome.Miss)

        // Offset > MaxSignedI32 (0x1_0000_0010, whose low 32 bits == 16!) must miss via full 64-bit check!
        rec.params[1] = 0x1_0000_0010
        s_addr = mem.WriteStubRec(2, &rec)
        Assert(MountAndRun(mut mem, &ov_get, abi, s_addr, [word.EncodeObjectUnchecked(4), 0, 0, 0], false).outcome == EmuOutcome.Miss)

        // Obj with ov == 0 must miss cleanly without reading NullRegion overflow slot.
        mem.WriteU32(EmuCageBase + 6 * 8 + Cast[u64](layout.ObjShapeId), 3)
        mem.WriteU32(EmuCageBase + 6 * 8 + Cast[u64](layout.ObjOverflow), 0)
        rec.params[1] = Cast[u64](layout.ObjectHeaderBytes)
        s_addr = mem.WriteStubRec(2, &rec)
        Assert(MountAndRun(mut mem, &ov_get, abi, s_addr, [word.EncodeObjectUnchecked(6), 0, 0, 0], false).outcome == EmuOutcome.Miss)

        // Obj index == 0 in tagged Value (0xFFFB_0000_0000_0000) must miss null-index guard cleanly.
        Assert(MountAndRun(mut mem, &ov_get, abi, s_addr, [u64(word.HiObject) << 32, 0, 0, 0], false).outcome == EmuOutcome.Miss)

        // GuardShape must reject InvalidShape == 0 even if StubRecord param[0] == 0!
        mem.WriteU32(EmuCageBase + 6 * 8 + Cast[u64](layout.ObjShapeId), 0)
        rec.params[0] = 0
        s_addr = mem.WriteStubRec(2, &rec)
        Assert(MountAndRun(mut mem, &ov_get, abi, s_addr, [word.EncodeObjectUnchecked(6), 0, 0, 0], false).outcome == EmuOutcome.Miss)
        rec.params[0] = 3

        // StoreOverflow: write to +24 leaves +8/+12 intact; write barrier allows Int32 into GcBarrier ov cell,
        // misses on Object ref into GcBarrier ov cell, and misses when CxBarrierState != 0.
        ov_set_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(0)),
            Op3(sem.StepOp.StoreOverflow, 1, RegArg(0), ParamArg(1), OperandArg(2)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(1)),
        ]
        ov_set := CompileFromOps(a, ic.StubKindSet, 21, 2, &ov_set_ops, abi).Must()
        mem.WriteU8(ov8_addr + Cast[u64](layout.ObjGc), cage.GcBarrier)
        rec.params[1] = Cast[u64](layout.ObjectHeaderBytes) + 8
        s_addr = mem.WriteStubRec(2, &rec)
        r_store_int := MountAndRun(mut mem, &ov_set, abi, s_addr, [word.EncodeObjectUnchecked(4), 0, word.BoxInt32(99), 0], false)
        Assert(r_store_int.outcome == EmuOutcome.Hit && r_store_int.rax == word.BoxInt32(99))
        Assert(mem.ReadU64(ov8_addr + 24) == word.BoxInt32(99) && mem.ReadU32(ov8_addr + 8) == 0xDEAD_BEEF && mem.ReadU32(ov8_addr + 12) == 2)

        // Object ref stored into GcBarrier overflow cell must miss to runtime barrier!
        r_store_ref := MountAndRun(mut mem, &ov_set, abi, s_addr, [word.EncodeObjectUnchecked(4), 0, word.EncodeObjectUnchecked(6), 0], false)
        Assert(r_store_ref.outcome == EmuOutcome.Miss)

        // Active marking (CxBarrierState = 1) must miss even on Int32!
        mem.WriteU8(ov8_addr + Cast[u64](layout.ObjGc), 0)
        mem.WriteU32(EmuCxBase + Cast[u64](layout.CxBarrierState), 1)
        Assert(MountAndRun(mut mem, &ov_set, abi, s_addr, [word.EncodeObjectUnchecked(4), 0, word.BoxInt32(101), 0], false).outcome == EmuOutcome.Miss)
        mem.WriteU32(EmuCxBase + Cast[u64](layout.CxBarrierState), 0)

        // 2. GuardBrandRange: 64-bit unsigned [lo, hi] inclusive, zero-extension, invalid shape_id==0 / inst_type==0 / 2^32 truncation guard.
        brand_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op3(sem.StepOp.GuardBrandRange, 2, RegArg(1), ParamArg(0), ParamArg(1)),
            Op1(sem.StepOp.GuardTrue, NoStubReg, RegArg(2)),
            Op2(sem.StepOp.LoadMember, 3, RegArg(0), ParamArg(2)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(3)),
        ]
        brand_tmpl := CompileFromOps(a, ic.StubKindGet, 22, 3, &brand_ops, abi).Must()
        mem.SetShapeRec(10, 40, realm.ProtoNull, 0)
        mem.WriteU32(EmuCageBase + 10 * 8 + Cast[u64](layout.ObjShapeId), 0x0F00_000A) // high gen bits masked cleanly
        mem.WriteU64(EmuCageBase + 10 * 8 + 16, word.BoxInt32(555))
        var brec := ic.StubRecord(
            next: ic.GenericStub, template: 0, ops: 0, case_id: 22,
            kind: ic.StubKindGet, op_count: 6, param_count: 3, chain_len: 1,
            params: [40, 42, 16, 0, 0],
        )
        var bs_addr := mem.WriteStubRec(3, &brec)
        Assert(MountAndRun(mut mem, &brand_tmpl, abi, bs_addr, [word.EncodeObjectUnchecked(10), 0, 0, 0], false).rax == word.BoxInt32(555))

        mem.SetShapeRec(10, 42, realm.ProtoNull, 0) // hi boundary inclusive
        Assert(MountAndRun(mut mem, &brand_tmpl, abi, bs_addr, [word.EncodeObjectUnchecked(10), 0, 0, 0], false).outcome == EmuOutcome.Hit)
        mem.SetShapeRec(10, 39, realm.ProtoNull, 0) // lo - 1
        Assert(MountAndRun(mut mem, &brand_tmpl, abi, bs_addr, [word.EncodeObjectUnchecked(10), 0, 0, 0], false).outcome == EmuOutcome.Miss)
        mem.SetShapeRec(10, 43, realm.ProtoNull, 0) // hi + 1
        Assert(MountAndRun(mut mem, &brand_tmpl, abi, bs_addr, [word.EncodeObjectUnchecked(10), 0, 0, 0], false).outcome == EmuOutcome.Miss)
        mem.SetShapeRec(10, 0, realm.ProtoNull, 0) // InvalidShapeRecord instance_type == 0
        Assert(MountAndRun(mut mem, &brand_tmpl, abi, bs_addr, [word.EncodeObjectUnchecked(10), 0, 0, 0], false).outcome == EmuOutcome.Miss)
        mem.SetShapeRec(10, 40, realm.ProtoNull, 0)
        // High 32 bits in `lo` (0x1_0000_0028) must NOT truncate to 40!
        brec.params[0] = 0x1_0000_0028
        brec.params[1] = 0x1_0000_002A
        bs_addr = mem.WriteStubRec(3, &brec)
        Assert(MountAndRun(mut mem, &brand_tmpl, abi, bs_addr, [word.EncodeObjectUnchecked(10), 0, 0, 0], false).outcome == EmuOutcome.Miss)

        // 3. LoadProtoHops across mixed HiObject and EncodeIntrinsicProto (with cross-subspace realm lookup), and LoadProtoOf.
        proto_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op2(sem.StepOp.LoadProtoHops, 2, RegArg(1), ParamArg(0)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
        ]
        _ = proto_ops
        proto_val_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op2(sem.StepOp.LoadProtoHops, 2, RegArg(1), ParamArg(0)),
            Op2(sem.StepOp.LoadSlot, 3, RegArg(2), ParamArg(1)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(3)),
        ]
        proto_tmpl := CompileFromOps(a, ic.StubKindGet, 23, 2, &proto_val_ops, abi).Must()
        // Hop 1: shape 20 -> EncodeIntrinsicProto(IntrinsicId.ObjectProto) in subspace 1 (`realm1`).
        // Obj 24 in `realm1.intrinsics` has shape 21 -> HiObject(obj 28). Obj 28 slot +16 holds 888.
        mem.SetShapeRec(20, cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 1)
        mem.WriteU64(EmuRealm1Base + Cast[u64](layout.RealmIntrinsics) + Cast[u64](realm.IntrinsicIndex(realm.IntrinsicId.ObjectProto) * 8), word.EncodeObjectUnchecked(24))
        mem.WriteU32(EmuCageBase + 24 * 8 + Cast[u64](layout.ObjShapeId), 21)
        mem.SetShapeRec(21, cell.InstanceOrdinary, word.EncodeObjectUnchecked(28), 0)
        mem.WriteU64(EmuCageBase + 28 * 8 + 16, word.BoxInt32(888))
        mem.WriteU32(EmuCageBase + 20 * 8 + Cast[u64](layout.ObjShapeId), 20)

        var prec := ic.StubRecord(
            next: ic.GenericStub, template: 0, ops: 0, case_id: 23,
            kind: ic.StubKindGet, op_count: 5, param_count: 2, chain_len: 1,
            params: [2, 16, 0, 0, 0],
        )
        var ps_addr := mem.WriteStubRec(4, &prec)
        r_ph := MountAndRun(mut mem, &proto_tmpl, abi, ps_addr, [word.EncodeObjectUnchecked(20), 0, 0, 0], false)
        Assert(r_ph.outcome == EmuOutcome.Hit && r_ph.rax == word.BoxInt32(888))

        // Invalid hop counts (0, 9, 0x1_0000_0002) and ProtoNull must miss safely!
        for bad_hops in [u64(0), u64(9), u64(0x1_0000_0002)] {
            prec.params[0] = bad_hops
            ps_addr = mem.WriteStubRec(4, &prec)
            Assert(MountAndRun(mut mem, &proto_tmpl, abi, ps_addr, [word.EncodeObjectUnchecked(20), 0, 0, 0], false).outcome == EmuOutcome.Miss)
        }
        prec.params[0] = 3 // hop 3 hits ProtoNull on shape 22
        mem.WriteU32(EmuCageBase + 28 * 8 + Cast[u64](layout.ObjShapeId), 22)
        mem.SetShapeRec(22, cell.InstanceOrdinary, realm.ProtoNull, 0)
        ps_addr = mem.WriteStubRec(4, &prec)
        Assert(MountAndRun(mut mem, &proto_tmpl, abi, ps_addr, [word.EncodeObjectUnchecked(20), 0, 0, 0], false).outcome == EmuOutcome.Miss)

        // 4. LoadLength (elems==0 -> 0), LoadElem/StoreElem (ring start wraparound + ElemsCapacity guard + hole sentinel miss).
        elem_get_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.GuardInt32, 1, OperandArg(1)),
            Op1(sem.StepOp.LoadElems, 2, RegArg(0)),
            Op1(sem.StepOp.LoadLength, 3, RegArg(2)),
            Op2(sem.StepOp.GuardInBounds, 1, RegArg(1), RegArg(3)),
            Op2(sem.StepOp.LoadElem, 4, RegArg(2), RegArg(1)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(4)),
        ]
        elem_get := CompileFromOps(a, ic.StubKindGet, 24, 0, &elem_get_ops, abi).Must()
        // Array object 32 with elems store 36: len=5, cap=8, start=0xFFFF_FFFE -> (0xFFFF_FFFE + 4) mod 2^32 = slot 2!
        obj32 := EmuCageBase + 32 * 8
        st36 := EmuCageBase + 36 * 8
        mem.WriteU32(obj32 + Cast[u64](layout.ObjShapeId), 1)
        mem.WriteU32(obj32 + Cast[u64](layout.ObjElements), 36)
        mem.WriteU32(st36 + Cast[u64](layout.ObjShapeId), Trunc[u32](elements.LayoutAnyStore))
        mem.WriteU32(st36 + Cast[u64](layout.ElemsLength), 5)
        mem.WriteU32(st36 + Cast[u64](layout.ElemsCapacity), 8)
        mem.WriteU32(st36 + Cast[u64](layout.ElemsStart), 0xFFFF_FFFE)
        mem.WriteU64(st36 + Cast[u64](layout.ElemsHeaderBytes) + 2 * 8, word.BoxInt32(4321))
        mem.WriteU64(st36 + Cast[u64](layout.ElemsHeaderBytes) + 3 * 8, word.Hole)

        r_el := MountAndRun(mut mem, &elem_get, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(4), 0, 0], false)
        Assert(r_el.outcome == EmuOutcome.Hit && r_el.rax == word.BoxInt32(4321))
        // Hole sentinel at index 5 (wrap slot 3) must miss!
        Assert(MountAndRun(mut mem, &elem_get, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(5), 0, 0], false).outcome == EmuOutcome.Miss)
        // Unchecked index >= ElemsCapacity (without GuardInBounds) must STILL miss via ElemsCapacity guard!
        unchecked_el := CompileFromOps(a, ic.StubKindGet, 25, 0, &[
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.GuardInt32, 1, OperandArg(1)),
            Op1(sem.StepOp.LoadElems, 2, RegArg(0)),
            Op2(sem.StepOp.LoadElem, 3, RegArg(2), RegArg(1)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(3)),
        ], abi).Must()
        mem.WriteU32(st36 + Cast[u64](layout.ElemsStart), 0)
        Assert(MountAndRun(mut mem, &unchecked_el, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(8), 0, 0], false).outcome == EmuOutcome.Miss)

        // 5. LoadCodeIndex rejects spoofed non-closure object (InstanceOrdinary holding int32(fn_idx) at +16) & Intrinsic returns Obj.
        call_ops := [
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadCodeIndex, 1, RegArg(0)),
            Op2(sem.StepOp.GuardSame, NoStubReg, RegArg(1), ParamArg(0)),
            Op1(sem.StepOp.CallJs, NoStubReg, OperandArg(0)),
        ]
        call_tmpl := CompileFromOps(a, ic.StubKindCall, 26, 1, &call_ops, abi).Must()
        mem.SetShapeRec(40, cell.InstanceFunction, realm.ProtoNull, 0)
        mem.SetShapeRec(41, cell.InstanceOrdinary, realm.ProtoNull, 0)
        // Obj 48: real closure with shape 40 & ClosureFunctionIndex = 7
        mem.WriteU32(EmuCageBase + 48 * 8 + Cast[u64](layout.ObjShapeId), 40)
        mem.WriteU64(EmuCageBase + 48 * 8 + Cast[u64](layout.ClosureFunctionIndex), 7)
        // Obj 52: ordinary object with shape 41 whose inline slot 0 (+16) holds Int32(7) (low 32 bits == 7!)
        mem.WriteU32(EmuCageBase + 52 * 8 + Cast[u64](layout.ObjShapeId), 41)
        mem.WriteU64(EmuCageBase + 52 * 8 + Cast[u64](layout.ClosureFunctionIndex), word.BoxInt32(7))

        var crec := ic.StubRecord(
            next: ic.GenericStub, template: 0, ops: 0, case_id: 26,
            kind: ic.StubKindCall, op_count: 4, param_count: 1, chain_len: 1,
            params: [7, 0, 0, 0, 0],
        )
        cs_addr := mem.WriteStubRec(5, &crec)
        r_call_ok := MountAndRun(mut mem, &call_tmpl, abi, cs_addr, [word.EncodeObjectUnchecked(48), 0, 0, 0], false)
        Assert(r_call_ok.outcome == EmuOutcome.Accessor && r_call_ok.r11 == word.EncodeObjectUnchecked(48))
        r_call_spoof := MountAndRun(mut mem, &call_tmpl, abi, cs_addr, [word.EncodeObjectUnchecked(52), 0, 0, 0], false)
        Assert(r_call_spoof.outcome == EmuOutcome.Miss)

        // Intrinsic: valid object vs Undefined slot vs OOB param >= IntrinsicCount
        glob_ops := [
            Op1(sem.StepOp.Intrinsic, 0, ParamArg(0)),
            Op1(sem.StepOp.LoadShape, 1, RegArg(0)),
            Op2(sem.StepOp.GuardShape, NoStubReg, RegArg(0), ParamArg(1)),
            Op2(sem.StepOp.LoadSlot, 2, RegArg(0), ParamArg(2)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(2)),
        ]
        glob_tmpl := CompileFromOps(a, ic.StubKindGlobal, 27, 3, &glob_ops, abi).Must()
        mem.WriteU64(EmuRealm0Base + Cast[u64](layout.RealmIntrinsics) + 16, word.EncodeObjectUnchecked(60))
        mem.WriteU32(EmuCageBase + 60 * 8 + Cast[u64](layout.ObjShapeId), 20)
        mem.WriteU64(EmuCageBase + 60 * 8 + 16, word.True)
        var grec := ic.StubRecord(
            next: ic.GenericStub, template: 0, ops: 0, case_id: 27,
            kind: ic.StubKindGlobal, op_count: 5, param_count: 3, chain_len: 1,
            params: [2, 20, 16, 0, 0],
        )
        var gs_addr := mem.WriteStubRec(6, &grec)
        r_g_ok := MountAndRun(mut mem, &glob_tmpl, abi, gs_addr, [0, 0, 0, 0], false)
        Assert(r_g_ok.outcome == EmuOutcome.Hit && r_g_ok.rax == word.True)
        grec.params[0] = Cast[u64](realm.IntrinsicCount)
        gs_addr = mem.WriteStubRec(6, &grec)
        Assert(MountAndRun(mut mem, &glob_tmpl, abi, gs_addr, [0, 0, 0, 0], false).outcome == EmuOutcome.Miss)

        // 6. EmitTableChainStep: stub_table_mask wraps 0x10002 -> 2 (chaining with r10 = stub[2]),
        //    wrapped 0x10000 -> 0 < FirstStub preserves r10 and falls back to EmuMissAddr,
        //    non-IcStub CodeKind or null CodeEntryAddr preserves r10 and falls back to EmuMissAddr.
        tbl_targets := IcTargets(
            miss_stub: DefaultMissStubId,
            interpret_stub: DefaultInterpretStubId,
            accessor_stub: DefaultAccessorStubId,
            chain_via_table: true,
            stub_table_id: DefaultStubTableClusterId,
            stub_table_mask: DefaultStubTableMask,
        )
        tbl_ops := [
            Op1(sem.StepOp.GuardUndefined, 0, OperandArg(0)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(0)),
        ]
        tbl_tmpl := CompileStubOps(a, ic.StubKindGet, 28, 0, &tbl_ops, abi, &tbl_targets).Must()
        // Stub 2 (next target) points to code entry 5 (CodeKindIcStub at EmuChainStubAddr).
        next_rec := ic.StubRecord(
            next: ic.GenericStub, template: (u32(trusted.CodeKindIcStub) << 28) | 5, ops: 0, case_id: 0,
            kind: ic.StubKindGet, op_count: 2, param_count: 0, chain_len: 1, params: [0; 5],
        )
        stub2_addr := mem.WriteStubRec(2, &next_rec)
        mem.WriteU64(EmuCodeTblBase + 5 * 16 + Cast[u64](layout.CodeEntryKindWord), trusted.PackCodeKindWord(trusted.CodeKindIcStub, 5, 0, 0))
        mem.WriteU64(EmuCodeTblBase + 5 * 16 + Cast[u64](layout.CodeEntryAddr), EmuChainStubAddr)

        // Head stub 7 has next = 0x1_0002 (masks to 2 under 0x0FFF!)
        var head_rec := ic.StubRecord(
            next: 0x1_0002, template: 0, ops: 0, case_id: 28,
            kind: ic.StubKindGet, op_count: 2, param_count: 0, chain_len: 2, params: [0; 5],
        )
        var head_addr := mem.WriteStubRec(7, &head_rec)
        // Trigger miss by passing Null instead of Undefined!
        r_ch_ok := MountAndRun(mut mem, &tbl_tmpl, abi, head_addr, [word.Null, 0, 0, 0], true)
        Assert(r_ch_ok.outcome == EmuOutcome.Chain && r_ch_ok.r10 == stub2_addr)

        // Next = 0x1_0000 masks to 0 (< FirstStub): must preserve r10 == head_addr and jump to EmuMissAddr!
        head_rec.next = 0x1_0000
        head_addr = mem.WriteStubRec(7, &head_rec)
        r_ch_wrap0 := MountAndRun(mut mem, &tbl_tmpl, abi, head_addr, [word.Null, 0, 0, 0], false)
        Assert(r_ch_wrap0.outcome == EmuOutcome.Miss && r_ch_wrap0.r10 == head_addr)

        // Wrong CodeKind or zero CodeEntryAddr must preserve r10 == head_addr and miss!
        head_rec.next = 2
        head_addr = mem.WriteStubRec(7, &head_rec)
        mem.WriteU64(EmuCodeTblBase + 5 * 16 + Cast[u64](layout.CodeEntryAddr), 0)
        r_ch_null := MountAndRun(mut mem, &tbl_tmpl, abi, head_addr, [word.Null, 0, 0, 0], false)
        Assert(r_ch_null.outcome == EmuOutcome.Miss && r_ch_null.r10 == head_addr)

        mem.WriteU64(EmuCodeTblBase + 5 * 16 + Cast[u64](layout.CodeEntryAddr), EmuChainStubAddr)
        mem.WriteU64(EmuCodeTblBase + 5 * 16 + Cast[u64](layout.CodeEntryKindWord), trusted.PackCodeKindWord(trusted.CodeKindRay, 5, 0, 0))
        r_ch_kind := MountAndRun(mut mem, &tbl_tmpl, abi, head_addr, [word.Null, 0, 0, 0], false)
        Assert(r_ch_kind.outcome == EmuOutcome.Miss && r_ch_kind.r10 == head_addr)

        // 7. LoadLength(elems==0 -> 0), StoreElem(start+idx + barrier), GuardBool -> GuardTrue / GuardFalse
        len0_tmpl := CompileFromOps(a, ic.StubKindGet, 29, 0, &[
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.LoadElems, 1, RegArg(0)),
            Op1(sem.StepOp.LoadLength, 2, RegArg(1)),
            Op1(sem.StepOp.BoxInt32, 3, RegArg(2)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(3)),
        ], abi).Must()
        // Corrupt NullRegion[ElemsLength] with non-zero canary to ensure elems==0 returns 0 without reading slot 0!
        mem.WriteU32(EmuCageBase + Cast[u64](layout.ElemsLength), 0xBEEF)
        mem.WriteU32(EmuCageBase + 64 * 8 + Cast[u64](layout.ObjShapeId), 1)
        mem.WriteU32(EmuCageBase + 64 * 8 + Cast[u64](layout.ObjElements), 0)
        r_len0 := MountAndRun(mut mem, &len0_tmpl, abi, 0, [word.EncodeObjectUnchecked(64), 0, 0, 0], false)
        Assert(r_len0.outcome == EmuOutcome.Hit && r_len0.rax == word.BoxInt32(0))

        // StoreElem with ring wrap and CT6.2 barrier check on ElementsStore
        el_set_tmpl := CompileFromOps(a, ic.StubKindSet, 30, 0, &[
            Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
            Op1(sem.StepOp.GuardInt32, 1, OperandArg(1)),
            Op1(sem.StepOp.LoadElems, 2, RegArg(0)),
            Op3(sem.StepOp.StoreElem, 3, RegArg(2), RegArg(1), OperandArg(2)),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(3)),
        ], abi).Must()
        mem.WriteU32(st36 + Cast[u64](layout.ElemsStart), 0xFFFF_FFFE)
        mem.WriteU8(st36 + Cast[u64](layout.ObjGc), cage.GcBarrier)
        r_es_int := MountAndRun(mut mem, &el_set_tmpl, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(4), word.BoxInt32(9876), 0], false)
        Assert(r_es_int.outcome == EmuOutcome.Hit && mem.ReadU64(st36 + Cast[u64](layout.ElemsHeaderBytes) + 2 * 8) == word.BoxInt32(9876))
        Assert(MountAndRun(mut mem, &el_set_tmpl, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(4), word.EncodeObjectUnchecked(64), 0], false).outcome == EmuOutcome.Miss)

        // GuardBool -> GuardTrue / GuardFalse unboxed 0/1 Bool checks
        bt_tmpl := CompileFromOps(a, ic.StubKindGet, 31, 0, &[
            Op1(sem.StepOp.GuardBool, 0, OperandArg(0)),
            Op1(sem.StepOp.GuardTrue, NoStubReg, RegArg(0)),
            Op0(sem.StepOp.TrueVal, 1),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(1)),
        ], abi).Must()
        Assert(MountAndRun(mut mem, &bt_tmpl, abi, 0, [word.True, 0, 0, 0], false).outcome == EmuOutcome.Hit)
        Assert(MountAndRun(mut mem, &bt_tmpl, abi, 0, [word.False, 0, 0, 0], false).outcome == EmuOutcome.Miss)
        Assert(MountAndRun(mut mem, &bt_tmpl, abi, 0, [word.BoxInt32(1), 0, 0, 0], false).outcome == EmuOutcome.Miss)

        bf_tmpl := CompileFromOps(a, ic.StubKindGet, 32, 0, &[
            Op1(sem.StepOp.GuardBool, 0, OperandArg(0)),
            Op1(sem.StepOp.GuardFalse, NoStubReg, RegArg(0)),
            Op0(sem.StepOp.FalseVal, 1),
            Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(1)),
        ], abi).Must()
        Assert(MountAndRun(mut mem, &bf_tmpl, abi, 0, [word.False, 0, 0, 0], false).outcome == EmuOutcome.Hit)
        Assert(MountAndRun(mut mem, &bf_tmpl, abi, 0, [word.True, 0, 0, 0], false).outcome == EmuOutcome.Miss)
    }
}

test "L8-06 icc: Spectre bounds-check index mask on LoadElem and StoreElem across Win64 and SysV" (sys: &System) {
    a := sys.arena
    targets := DefaultIcTargets()
    off_opts := IcCompileOptions.Default()
    on_opts := IcCompileOptions(spectre_index_mask: true)
    Assert(!off_opts.spectre_index_mask)

    elem_get_ops := [
        Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
        Op1(sem.StepOp.GuardInt32, 1, OperandArg(1)),
        Op1(sem.StepOp.LoadElems, 2, RegArg(0)),
        Op1(sem.StepOp.LoadLength, 3, RegArg(2)),
        Op2(sem.StepOp.GuardInBounds, 1, RegArg(1), RegArg(3)),
        Op2(sem.StepOp.LoadElem, 4, RegArg(2), RegArg(1)),
        Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(4)),
    ]
    elem_set_ops := [
        Op1(sem.StepOp.GuardObject, 0, OperandArg(0)),
        Op1(sem.StepOp.GuardInt32, 1, OperandArg(1)),
        Op1(sem.StepOp.LoadElems, 2, RegArg(0)),
        Op3(sem.StepOp.StoreElem, 3, RegArg(2), RegArg(1), OperandArg(2)),
        Op1(sem.StepOp.ReturnVal, NoStubReg, RegArg(3)),
    ]

    for abi in [IcAbi.Win64, IcAbi.SysV] {
        base_get := CompileStubOps(a, ic.StubKindGet, 40, 0, &elem_get_ops, abi, &targets).Must()
        off_get := CompileStubOpsWithOptions(a, ic.StubKindGet, 40, 0, &elem_get_ops, abi, &targets, off_opts).Must()
        on_get := CompileStubOpsWithOptions(a, ic.StubKindGet, 40, 0, &elem_get_ops, abi, &targets, on_opts).Must()
        Assert(base_get.code_len == off_get.code_len && off_get.Bytes().Len() == base_get.Bytes().Len())
        for i in 0..base_get.Bytes().Len() {
            Assert(base_get.Bytes()[i] == off_get.Bytes()[i])
        }
        Assert(on_get.code_len > base_get.code_len)

        base_set := CompileStubOps(a, ic.StubKindSet, 41, 0, &elem_set_ops, abi, &targets).Must()
        off_set := CompileStubOpsWithOptions(a, ic.StubKindSet, 41, 0, &elem_set_ops, abi, &targets, off_opts).Must()
        on_set := CompileStubOpsWithOptions(a, ic.StubKindSet, 41, 0, &elem_set_ops, abi, &targets, on_opts).Must()
        Assert(base_set.code_len == off_set.code_len && on_set.code_len > base_set.code_len)

        var mem := NewEmuMem()
        obj32 := EmuCageBase + 32 * 8
        st36 := EmuCageBase + 36 * 8
        mem.WriteU32(obj32 + Cast[u64](layout.ObjShapeId), 1)
        mem.WriteU32(obj32 + Cast[u64](layout.ObjElements), 36)
        mem.WriteU32(st36 + Cast[u64](layout.ObjShapeId), Trunc[u32](elements.LayoutAnyStore))
        mem.WriteU8(st36 + Cast[u64](layout.ObjGc), 0)

        // Cap 0 & Cap 1: mask must clamp to 0 without u32 underflow wraparound; idx >= cap must miss cleanly.
        mem.WriteU32(st36 + Cast[u64](layout.ElemsStart), 0)
        mem.WriteU32(st36 + Cast[u64](layout.ElemsLength), 0)
        mem.WriteU32(st36 + Cast[u64](layout.ElemsCapacity), 0)
        Assert(MountAndRun(mut mem, &on_get, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(0), 0, 0], false).outcome == EmuOutcome.Miss)

        mem.WriteU32(st36 + Cast[u64](layout.ElemsLength), 1)
        mem.WriteU32(st36 + Cast[u64](layout.ElemsCapacity), 1)
        mem.WriteU64(st36 + Cast[u64](layout.ElemsHeaderBytes), word.BoxInt32(11))
        r1_ok := MountAndRun(mut mem, &on_get, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(0), 0, 0], false)
        Assert(r1_ok.outcome == EmuOutcome.Hit && r1_ok.rax == word.BoxInt32(11))
        Assert(MountAndRun(mut mem, &on_get, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(1), 0, 0], false).outcome == EmuOutcome.Miss)

        // Cap 2, 3, 5 (non-power-of-two) and 8 with ElemsStart ring wraparound (`0xFFFF_FFFE`).
        for cap_v in [u32(2), u32(3), u32(5)] {
            mem.WriteU32(st36 + Cast[u64](layout.ElemsStart), 0)
            mem.WriteU32(st36 + Cast[u64](layout.ElemsLength), cap_v)
            mem.WriteU32(st36 + Cast[u64](layout.ElemsCapacity), cap_v)
            mem.WriteU64(st36 + Cast[u64](layout.ElemsHeaderBytes) + u64(cap_v - 1) * 8, word.BoxInt32(Trunc[i32](cap_v * 100)))
            r_hit := MountAndRun(mut mem, &on_get, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(Trunc[i32](cap_v - 1)), 0, 0], false)
            Assert(r_hit.outcome == EmuOutcome.Hit && r_hit.rax == word.BoxInt32(Trunc[i32](cap_v * 100)))
            Assert(MountAndRun(mut mem, &on_get, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(Trunc[i32](cap_v)), 0, 0], false).outcome == EmuOutcome.Miss)
        }

        // Ring wraparound (`start = 0xFFFF_FFFE, idx = 4 -> slot 2`), hole miss, and StoreElem + barrier miss.
        mem.WriteU32(st36 + Cast[u64](layout.ElemsLength), 5)
        mem.WriteU32(st36 + Cast[u64](layout.ElemsCapacity), 8)
        mem.WriteU32(st36 + Cast[u64](layout.ElemsStart), 0xFFFF_FFFE)
        mem.WriteU64(st36 + Cast[u64](layout.ElemsHeaderBytes) + 2 * 8, word.BoxInt32(7007))
        mem.WriteU64(st36 + Cast[u64](layout.ElemsHeaderBytes) + 3 * 8, word.Hole)
        r_wrap := MountAndRun(mut mem, &on_get, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(4), 0, 0], false)
        Assert(r_wrap.outcome == EmuOutcome.Hit && r_wrap.rax == word.BoxInt32(7007))
        Assert(MountAndRun(mut mem, &on_get, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(5), 0, 0], false).outcome == EmuOutcome.Miss)

        r_set_ok := MountAndRun(mut mem, &on_set, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(4), word.BoxInt32(9009), 0], false)
        Assert(r_set_ok.outcome == EmuOutcome.Hit && mem.ReadU64(st36 + Cast[u64](layout.ElemsHeaderBytes) + 2 * 8) == word.BoxInt32(9009))

        mem.WriteU8(st36 + Cast[u64](layout.ObjGc), cage.GcBarrier)
        Assert(MountAndRun(mut mem, &on_set, abi, 0, [word.EncodeObjectUnchecked(32), word.BoxInt32(4), word.EncodeObjectUnchecked(32), 0], false).outcome == EmuOutcome.Miss)
    }
}
