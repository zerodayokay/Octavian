// Why: sloppy and strict functions need ECMAScript mapped or unmapped arguments objects
// built from the running frame's spilled or overflow arguments.
// What: CreateArgumentsObject.
// How: reads arguments from the frame's argument cells or overflow area, seeds dense
// elements and length, and links mapped parameter cells into the exotic store.

import oct_front.lumen
import oct_heap.cage
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm

/// The usual stack buffer size. Larger maps seed a larger store so every mapped index exists before installation.
const ArgsChunk: int = 64

// length, @@iterator and callee in spec creation order.
const ArgsInlineSlots: int = 3

const NoParamCells: [0]u32 = []

/// The attributes of `length` and of a mapped object's `callee`: writable and configurable, not enumerable
/// (10.4.4.6 step 4, 10.4.4.7 step 20).
const ArgsPropAttrs: u8 = shape.AttrWritable | shape.AttrConfigurable

/// Argument `i` of the Lumen frame at `fp`, whose function has A `arity` and R `regs` and whose prologue has run.
FrameArg(env: &Env, fp: u64, arity: u16, regs: u16, i: u32): word.Value {
    cell_index := if i < u32(arity) { stack.CellArgsBase +% u64(i) } else { stack.CellArgsBase +% u64(regs) +% u64(i) }
    return env.vs.ReadFrameCell(fp, cell_index)
}

// ECMA-262 10.4.4.6 CreateUnmappedArgumentsObject (sec-createunmappedargumentsobject)
// ECMA-262 10.4.4.7 CreateMappedArgumentsObject (sec-createmappedargumentsobject)
/// The arguments object of the running Lumen frame at `fp`: mapped when `mapped` (a sloppy function with simple
/// parameters, 10.2.11 step 22), `param_cells` then naming the parameter cell each index maps (0 for none, at most
/// min(argc, A) entries); unmapped otherwise, `param_cells` empty. Returns the object, or a sentinel.
/// Install @@iterator and the restricted callee accessor from the frame realm;
/// neither is read from a user-modifiable prototype.
export CreateArgumentsObject(env: mut Env, fp: u64, mapped: bool, param_cells: []u32): word.Value {
    var buf: [ArgsChunk]word.Value = [word.Undefined; ArgsChunk]
    return ArgsIn(env, fp, mapped, param_cells, mut buf) else err {
        Fault(env, err)
    }
}

// ECMA-262 10.2.11 FunctionDeclarationInstantiation (sec-functiondeclarationinstantiation), step 22.
CreateArgsAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    mode := i64(x.ins.operands[1].val)
    run := x.ins.operands[2]
    if mode == i64(lumen.ArgsUnmapped) && run.count == 0 {
        return CreateArgumentsObject(env, fp, false, &NoParamCells)
    }
    e := env.code.GetFunction(stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))) else {
        return InternalIn(env)
    }
    end := i64(run.val) + i64(run.count)
    d := x.ins.operands[0].val
    if mode != i64(lumen.ArgsMapped) || x.strict || run.count != u32(e.Arity()) || end > 1 + i64(e.Arity()) + i64(e.Regs()) ||
        (run.count > 0 && (run.val <= u32(e.Arity()) || (d >= run.val && i64(d) < end))) {
        return InternalIn(env)
    }
    // 10.4.4.7 step 19.b.ii: an omitted argument has no element or mapping.
    argc := Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc))
    n := Cast[int](if argc < run.count { argc } else { run.count })
    start := Reg(x, 2)
    if n <= ArgsChunk {
        var cells: [ArgsChunk]u32 = [0; ArgsChunk]
        var buf: [ArgsChunk]word.Value = [word.Undefined; ArgsChunk]
        return MappedArgsIn(env, fp, start, mut cells[..n], mut buf)
    }
    // Uses a sub-arena because the scratch arena has no mark and release.
    var scratch := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer scratch.Free()
    cells := scratch.Slice[u32](n) else {
        return Fault(env, OutOfMemory)
    }
    buf := scratch.Slice[word.Value](n) else {
        return Fault(env, OutOfMemory)
    }
    return MappedArgsIn(env, fp, start, mut cells[..], mut buf[..])
}

MappedArgsIn(env: mut Env, fp: u64, start: u32, cells: mut []u32, buf: mut []word.Value): word.Value {
    var has_map := false
    for i in 0..cells.Len() {
        capture := env.vs.ReadReg(fp, start + Trunc[u32](i))
        c := ParameterCell(&*env.s, capture) else {
            return InternalIn(env)
        }
        cells[i] = c
        has_map = has_map || c != 0
    }
    // With no mapped index (for instance, the last duplicate received no argument), allocate no map.
    count := if has_map { cells.Len() } else { 0 }
    return ArgsIn(env, fp, true, cells[..count], buf) else err {
        Fault(env, err)
    }
}

// A RegRun is structurally checked, but its registers carry values. Check HV4 without the
// field accessors' assertions before treating a value as a private parameter's storage.
ParameterCell(s: &string.StrHeap, capture: word.Value): ?u32 {
    if capture == word.Undefined {
        return some(0)
    }
    if !word.IsObject(capture) {
        return none
    }
    idx := closure.CaptureCell(capture)
    bt := &*s.bt
    block := idx >> 12
    if idx == 0 || block >= bt.CommittedLen() {
        return none
    }
    d := bt.GetDesc(block)
    if d.owner != s.agent_cx.agent_id {
        return none
    }
    if d.state == trusted.BlockStateNursery {
        bounds := s.nursery.Bounds(bt, &*s.agent_cx, idx)
        if cage.CheckHv4(bounds, idx, 0, cage.CellHeaderBytes, closure.CellBytes) != cage.Hv4Status.Ok {
            return none
        }
    }
    r := bt.ReadCell(s.c, idx, closure.CellBytes) else {
        return none
    }
    if r.U32(cage.OffShapeId) != closure.CellLayout || r.U8(cage.OffGc) & cage.GcForwarded != 0 {
        return none
    }
    v := r.Value(closure.OffCellValue)
    return if word.IsInternalSpecial(v) || word.IsSentinel(v) { none } else { some(idx) }
}

ArgsIn(env: mut Env, fp: u64, mapped: bool, param_cells: []u32, buf: mut []word.Value): vm.Error!word.Value {
    argc := Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc))
    if Cast[u64](param_cells.Len()) > u64(argc) {
        fail vm.RangeError
    }
    // Size the dense store once. Appending each overflow argument through
    // DefineOwnProperty repeatedly allocates and copies the same prefix.
    n := Cast[int](argc)
    if n <= buf.Len() {
        return try ArgsFromFrame(env, fp, mapped, param_cells, mut buf[..n])
    }
    var sc := env.scratch.Sub() else { fail OutOfMemory }
    defer sc.Free()
    all_args := sc.Slice[word.Value](n) else { fail OutOfMemory }
    return try ArgsFromFrame(env, fp, mapped, param_cells, mut all_args[..])
}

// Shape selection needs only presence. Read each intrinsic again at the
// point of installation, after allocation of the arguments accessor pair.
ArgumentsHasIntrinsic(env: &Env, id: realm.IntrinsicId): bool {
    return word.IsObject(env.realm.GetIntrinsic(id))
}

ArgsFromFrame(env: mut Env, fp: u64, mapped: bool, param_cells: []u32, buf: mut []word.Value): vm.Error!word.Value {
    e := env.code.GetFunction(stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))) else {
        fail vm.RangeError
    }
    // 1-4 (unmapped) and 1-11, 16 (mapped). Both shapes have an own length.
    t := if mapped { cell.InstanceMappedArguments } else { cell.InstanceUnmappedArguments }
    words := if mapped { exotic.MappedInternalWords } else { exotic.UnmappedInternalWords }
    root := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), Cast[u8](ArgsInlineSlots), Trunc[u8](words), env.realm.Subspace(), 0))
    var sid := try env.ss.AddDataProperty(root, env.names.length, ArgsPropAttrs)
    // 7 / 20. Use the original intrinsic even if Array.prototype.values changed.
    has_iterator := env.names.iterator != 0 && ArgumentsHasIntrinsic(&*env, realm.IntrinsicId.ArrayProtoValues)
    if has_iterator {
        sid = try env.ss.AddDataProperty(sid, env.names.iterator, ArgsPropAttrs)
    }
    // 8 / 21. The unmapped callee is a non-configurable accessor pair. In a
    // bootstrap realm with no installed builtins the thrower does not yet exist.
    has_thrower := !mapped && ArgumentsHasIntrinsic(&*env, realm.IntrinsicId.ThrowTypeError)
    if mapped {
        sid = try env.ss.AddDataProperty(sid, env.names.callee, ArgsPropAttrs)
    } else if has_thrower {
        sid = try env.ss.AddAccessorProperty(sid, env.names.callee, 0)
    }
    rec := env.ss.GetShape(sid)
    // 5-6 / 15. Read the live frame once, after all shape setup.
    for i in 0..buf.Len() {
        buf[i] = FrameArg(&*env, fp, e.Arity(), e.Regs(), Trunc[u32](Cast[u64](i)))
    }
    var h := HeapOf(mut *env.s)
    var slots: [ArgsInlineSlots]word.Value = [word.Undefined; ArgsInlineSlots]
    used := Cast[int](rec.prop_count)
    if has_thrower {
        thrower := env.realm.GetIntrinsic(realm.IntrinsicId.ThrowTypeError)
        slots[used - 1] = try prop.NewAccessorPair(mut h, thrower, thrower)
    }
    slots[0] = word.BoxInt32(Cast[i32](buf.Len()))
    if has_iterator {
        slots[1] = env.realm.GetIntrinsic(realm.IntrinsicId.ArrayProtoValues)
    }
    var obj: u32 = 0
    if mapped {
        slots[used - 1] = env.vs.ReadFrameCell(fp, stack.CellCallee)
        obj = try exotic.CreateMappedArguments(mut h, sid, &rec, buf[..], param_cells, slots[..used])
    } else {
        obj = try exotic.CreateUnmappedArguments(mut h, sid, &rec, buf[..], slots[..used])
    }
    return word.EncodeObject(obj) else { fail vm.RangeError }
}
