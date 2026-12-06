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
/// OCT: @@iterator (%Array.prototype.values%, step 7 and 20) and the unmapped `callee` accessor
/// (%ThrowTypeError%, step 8) require installed realm intrinsics and well-known symbol keys.
export CreateArgumentsObject(env: mut Env, fp: u64, mapped: bool, param_cells: []u32): word.Value {
    var buf: [ArgsChunk]word.Value = [word.Undefined; ArgsChunk]
    return ArgsIn(env, fp, mapped, param_cells, mut buf[..]) else err {
        Fault(env, err)
    }
}

// ECMA-262 10.2.11 FunctionDeclarationInstantiation (sec-functiondeclarationinstantiation), step 22.
CreateArgsAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    mode := x.ins.operands[1].val
    run := x.ins.operands[2]
    if mode == i64(lumen.ArgsUnmapped) && run.count == 0 {
        return CreateArgumentsObject(env, fp, false, NoParamCells[..])
    }
    e := env.code.GetFunction(stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))) else {
        return InternalIn(env)
    }
    end := run.val + i64(run.count)
    d := x.ins.operands[0].val
    if mode != i64(lumen.ArgsMapped) || x.strict || run.count != u32(e.Arity()) || end > 1 + i64(e.Arity()) + i64(e.Regs()) ||
        (run.count > 0 && (run.val <= i64(e.Arity()) || (d >= run.val && d < end))) {
        return InternalIn(env)
    }
    // 10.4.4.7 step 19.b.ii: an omitted argument has no element or mapping.
    argc := Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc))
    n := Cast[int](if argc < run.count { argc } else { run.count })
    start := Reg(x, 2)
    if n <= ArgsChunk {
        var cells: [ArgsChunk]u32 = [0; ArgsChunk]
        var buf: [ArgsChunk]word.Value = [word.Undefined; ArgsChunk]
        return MappedArgsIn(env, fp, start, mut cells[..n], mut buf[..])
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
    e := env.code.GetFunction(stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))) else {
        fail vm.RangeError
    }
    // 1. Let len be the number of elements in argumentsList.
    argc := Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc))
    if param_cells.Len() > buf.Len() || Cast[u64](param_cells.Len()) > u64(argc) {
        fail vm.RangeError
    }
    capacity := Trunc[u32](buf.Len())
    first := if argc < capacity { argc } else { capacity }
    // 2-4 (unmapped) and 3-11 (mapped): the object with its prototype %Object.prototype% and, step 4 (unmapped) or 16
    // (mapped), `length` = len; step 20, `callee` = func, for a mapped one.
    t := if mapped { cell.InstanceMappedArguments } else { cell.InstanceUnmappedArguments }
    words := if mapped { exotic.MappedInternalWords } else { exotic.UnmappedInternalWords }
    root := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 2, Trunc[u8](words), env.realm.Subspace(), 0))
    var sid := try env.ss.AddDataProperty(root, env.names.length, ArgsPropAttrs)
    if mapped {
        sid = try env.ss.AddDataProperty(sid, env.names.callee, ArgsPropAttrs)
    }
    rec := env.ss.GetShape(sid)
    for i in 0..first {
        buf[Cast[int](i)] = FrameArg(&*env, fp, e.Arity(), e.Regs(), i)
    }
    var h := HeapOf(mut *env.s)
    // 5-6 (unmapped) and 15 (mapped): CreateDataPropertyOrThrow(obj, ! ToString(index), argumentsList[index]) for each
    // index: the Any store. 12-19 (mapped): the parameter map from the cell run.
    var obj: u32 = 0
    if mapped {
        m_slots := [word.BoxInt32(Cast[i32](argc)), env.vs.ReadFrameCell(fp, stack.CellCallee)]
        obj = try exotic.CreateMappedArguments(mut h, sid, &rec, buf[..Cast[int](first)], param_cells, m_slots[..])
    } else {
        u_slots := [word.BoxInt32(Cast[i32](argc))]
        obj = try exotic.CreateUnmappedArguments(mut h, sid, &rec, buf[..Cast[int](first)], u_slots[..])
    }
    o := word.EncodeObject(obj) else {
        fail vm.RangeError
    }
    if first == argc {
        // 9 (unmapped) and 22 (mapped). Return obj.
        return o
    }
    // The arguments past the buffer, each an own data property in order, the object in a temporary across each
    // define's allocation; `argc` was read before the reservation, which raises a native frame's cell 3.
    held := ReserveTopWith(env, [o][..]) else {
        return word.Exc
    }
    defer Release(env, held)
    return DefineRestArgs(env, &held, fp, e.Arity(), e.Regs(), first, argc) else err {
        Fault(env, err)
    }
}

// Defines arguments `first` to `argc - 1` of the frame at `fp` on the arguments object in temporary 0 of `t`, each read
// from its frame cell just before its define: the object, or a sentinel.
DefineRestArgs(env: mut Env, t: &Temps, fp: u64, arity: u16, regs: u16, first: u32, argc: u32): vm.Error!word.Value {
    for i in first..argc {
        r := try DefineIn(env, t.Load(&*env.vs, 0), prop.PropertyKey.Index(i: i), FrameArg(&*env, fp, arity, regs, i))
        if word.IsSentinel(r) {
            return r
        }
    }
    // 9 (unmapped) and 22 (mapped). Return obj.
    return t.Load(&*env.vs, 0)
}
