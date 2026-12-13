// Why: when Ray exits on Call, New, closure creation, or `this` coercion, the runtime
// must resolve the callee and build frames or closure cells using mut Env.
// What: internal handlers CallAt, FinishCallAt, EnterRay, CreateClosureAt, and
// CreateClosureWithHome.
// How: resumes Ray-to-Ray calls without native recursion, invokes native/JIT callees inline,
// and creates closures with inline or overflow captures and lazy .prototype bits.

import oct_front.lumen
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_platform.vm

// ECMA-262 13.3.6.2 EvaluateCall (sec-evaluatecall) and 13.3.5.1.1 EvaluateNew (sec-evaluatenew), from the operands
// of the Call, CallUndefThis or New at `pc` of the frame at `fp` (`x`), the arguments the register run at operand
// `run_i`. A call of a Ray-kind function pushes its frame with the call's offset as its return state and resumes Ray in
// it, so its Return delivers to the call's destination as any Ray return does (03 4.1.2), with no native recursion; a
// native or generated callee, and every [[Construct]] (whose result is `this` when the body answers a primitive,
// 10.2.2 step 10), runs here and its value goes to the destination.
CallAt(env: mut Env, fp: u64, pc: u32, x: &Exited, this: word.Value, run_i: int, construct: bool): Resume {
    f := In(&*env, fp, x, 1)
    o := x.ins.operands[run_i]
    run := ArgRun(fp: fp, first: Trunc[u32](o.val), count: o.count)
    // Script's calls reach the callee here, not through Call or Construct, so their coverage marks are here too.
    RayRt.Cov(&*env.s.agent_cx, if construct { CovConstruct } else { CovCall })
    if construct {
        // EvaluateNew 7. Return ? Construct(constructor, argList), the operand `nt` being newTarget.
        return FinishCallAt(env, fp, pc, x, Invoke(env, f, word.Undefined, this, &NoArgs, run, true))
    }
    var v := word.Undefined
    // EvaluateCall 4-6: IsCallable is Resolve's classification; Call(func, thisValue, argList).
    r := Resolve(env, f, this, word.Undefined, false) else err {
        return Resume(fp: fp, pc: pc, raise: Fault(env, err))
    }
    match r.kind {
        Kind.Ray(fn_index, arity, regs) {
            // Cross-realm, generator, and async calls route through `CallRay` so realm switching and
            // generator/async entry run cleanly.
            if CanEnterRayDirect(&*env, r.target) {
                if callee := EnterRay(env, In(&*env, fp, x, 1), &r, run, fn_index, arity, regs, pc) {
                    return Resume(fp: callee, pc: 0, raise: word.Undefined)
                }
                return Resume(fp: fp, pc: pc, raise: word.Exc)
            }
            v = InvokeResolved(env, In(&*env, fp, x, 1), &r, &NoArgs, run, false)
        }
        Kind.Compiled(fn_index, entry) {
            // While debugger stepping is armed (`InterruptStepBit`), bypass `EnterJit` straight into Ray so
            // `StepWithDebugCore` floods and pauses at statement 0 of compiled callees.
            if env.pk.Has(InterruptStepBit) {
                if CanEnterRayDirect(&*env, r.target) {
                    if callee := EnterRay(env, In(&*env, fp, x, 1), &r, run, fn_index, entry.Arity(), entry.Regs(), pc) {
                        return Resume(fp: callee, pc: 0, raise: word.Undefined)
                    }
                    return Resume(fp: fp, pc: pc, raise: word.Exc)
                }
                var ray_r := r
                ray_r.kind = Kind.Ray(fn_index: fn_index, arity: entry.Arity(), regs: entry.Regs())
                return FinishCallAt(env, fp, pc, x, InvokeResolved(env, In(&*env, fp, x, 1), &ray_r, &NoArgs, run, false))
            }
            // Ray's call bytecode bypasses Invoke and its native stack check.
            if word.IsSentinel(StackIn(env)) {
                return Resume(fp: fp, pc: pc, raise: word.Exc)
            }
            return FinishCallAt(env, fp, pc, x, EnterJit(env, &r, &NoArgs, run, fn_index, entry))
        }
        _ {
            v = InvokeResolved(env, In(&*env, fp, x, 1), &r, &NoArgs, run, false)
        }
    }
    return FinishCallAt(env, fp, pc, x, v)
}

// Delivers the result of a call that left the Ray frame loop.
FinishCallAt(env: mut Env, fp: u64, pc: u32, x: &Exited, v: word.Value): Resume {
    if word.IsSentinel(v) {
        return Resume(fp: fp, pc: pc, raise: v)
    }
    env.vs.WriteReg(fp, Reg(x, 0), v)
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// Pushes Ray-kind callee `r` of `f` for a call at `call_pc` of the caller's frame, with the arguments of `run`, and
// runs its prologue (03 4.1.2 steps 2 and 3): its base, or none with the throw pending (a RangeError of the depth or
// the VM stack, or an internal error for a body with no verified code).
EnterRay(env: mut Env, f: word.Value, r: &Resolved, run: ArgRun, fn_index: u32, arity: u16, regs: u16, call_pc: u32): ?u64 {
    // 03 4.1.2 step 3: a body whose code pointer is null is built and verified first.
    // OCT: a function with no verified code returns an internal error.
    if env.code.States().Verified(fn_index).IsNone() {
        _ = InternalIn(env)
        return none
    }
    callee := PushCallee(env, f, r, &NoArgs, run, fn_index, arity, regs, u64(call_pc)) else {
        return none
    }
    Prologue(mut *env.vs, callee, arity, regs, Trunc[u32](env.vs.ReadFrameCell(callee, stack.CellArgc)))
    return some(callee)
}

// True when `target` is a same-realm synchronous Ray function eligible for direct frame-push without wrapper.
CanEnterRayDirect(env: &Env, target: word.Value): bool {
    if !word.IsObject(target) {
        return false
    }
    f_idx := word.RefIndex(target)
    t := LookShape(env, f_idx).instance_type
    if t == cell.InstanceGeneratorFunction || t == cell.InstanceAsyncFunction || t == cell.InstanceAsyncGeneratorFunction {
        return false
    }
    rid := env.s.bt.CellLoadRef32(env.s.c, f_idx, closure.OffHomeObject, closure.OffFunctionRealm)
    return rid == 0 || rid == env.realm.Id()
}

// ECMA-262 10.2.1.2 OrdinaryCallBindThis (sec-ordinarycallbindthis) steps 5 and 6 for a sloppy function: `this`
// undefined or null becomes the global `this` (`GlobalObjectOf`), a primitive its wrapper (ToObject).
CoerceThisAt(env: mut Env, fp: u64): word.Value {
    t := env.vs.ReadReg(fp, 0)
    if word.IsObject(t) {
        return word.Undefined
    }
    if t == word.Undefined || t == word.Null {
        g := GlobalObjectOf(env)
        if g != word.Undefined {
            env.vs.WriteReg(fp, 0, g)
        }
        return word.Undefined
    }
    o := ToObject(env, t)
    if word.IsSentinel(o) {
        return o
    }
    env.vs.WriteReg(fp, 0, o)
    return word.Undefined
}

// ECMA-262 10.2.3 OrdinaryFunctionCreate (sec-ordinaryfunctioncreate), 10.2.5 MakeConstructor (sec-makeconstructor),
// 10.2.9 SetFunctionName and 10.2.10 SetFunctionLength, for the CreateClosure of function index `fn_index` in the
// frame at `fp`, whose destination is register `dest`: supports all FunctionKinds, owning realm id, and `> 64`
// captures via `closure.NewCaptureList` (CL7).
CreateClosureAt(env: mut Env, fp: u64, dest: u32, fn_index: u32): word.Value {
    return CreateClosureWithHome(env, fp, dest, fn_index, word.Undefined)
}

/// Creates a closure for `fn_index` from parent frame `fp` with optional `home` object (`super`).
CreateClosureWithHome(env: mut Env, fp: u64, dest: u32, fn_index: u32, home: word.Value): word.Value {
    spec := ClosureHeaderOf(&*env, fn_index) else {
        return InternalIn(env)
    }
    var owner := home
    if spec.lexical_home {
        ctx := ContextOf(&*env, fp)
        owner = LexicalCallee(&*env, fp, &ctx)
    }
    return NewClosure(env, fp, dest, fn_index, owner, &spec) else err {
        Fault(env, err)
    }
}

struct ClosureHeader {
    info: lumen.ImageFunctionInfo
    lexical_home: bool
    t: u16
    n: int
}

ClosureHeaderOf(env: &Env, fn_index: u32): ?ClosureHeader {
    img := env.code.States().Verified(fn_index) else {
        return none
    }
    bytes := img.Bytes()
    info := lumen.ImageFunction(bytes) else {
        return none
    }
    t := ClosureType(info.kind) else {
        return none
    }
    n := lumen.ImageCaptureCount(bytes)
    lexical_home := InheritsHomeObject(info.kind, lumen.ImageFlags(bytes))
    return some(ClosureHeader(info: info, t: t, n: n, lexical_home: lexical_home))
}

// Reads capture descriptor `j` of verified function `fn_index` (borrows `env.code` briefly).
ClosureCaptureDescAt(env: &Env, fn_index: u32, j: int): ?lumen.CaptureDesc {
    img := env.code.States().Verified(fn_index) else {
        return none
    }
    return lumen.ImageCapture(img.Bytes(), j)
}

// The instance type of a closure of `kind`: covers all JS/TS function kinds.
ClosureType(kind: lumen.FunctionKind): ?u16 {
    return match kind {
        lumen.FunctionKind.Normal { some(cell.InstanceFunction) }
        lumen.FunctionKind.Arrow { some(cell.InstanceArrowFunction) }
        lumen.FunctionKind.Method { some(cell.InstanceMethodFunction) }
        lumen.FunctionKind.Getter { some(cell.InstanceMethodFunction) }
        lumen.FunctionKind.Setter { some(cell.InstanceMethodFunction) }
        lumen.FunctionKind.BaseCtor { some(cell.InstanceClassConstructor) }
        lumen.FunctionKind.DerivedCtor { some(cell.InstanceClassConstructor) }
        lumen.FunctionKind.Generator { some(cell.InstanceGeneratorFunction) }
        lumen.FunctionKind.Async { some(cell.InstanceAsyncFunction) }
        lumen.FunctionKind.AsyncArrow { some(cell.InstanceAsyncFunction) }
        lumen.FunctionKind.AsyncGenerator { some(cell.InstanceAsyncGeneratorFunction) }
        lumen.FunctionKind.FieldInit { some(cell.InstanceMethodFunction) }
        lumen.FunctionKind.StaticBlock { some(cell.InstanceMethodFunction) }
        _ { none }
    }
}

// The word a closure's capture `d` takes from the creating frame at `fp` of `vs` (03 1.5): a register's value or cell
// word, or the creating closure's own capture slot, read through `h`. Reads only.
CaptureOf(h: &elements.ObjectHeap, vs: &stack.VmStack, fp: u64, d: &lumen.CaptureDesc): word.Value {
    return match d.src_kind {
        lumen.CaptureSrc.ParentReg { vs.ReadReg(fp, d.index) }
        lumen.CaptureSrc.ParentCell { vs.ReadReg(fp, d.index) }
        lumen.CaptureSrc.ParentCapture { OwnCaptureOf(h, vs, fp, d.index) }
        lumen.CaptureSrc.ImportCell { word.Undefined }
    }
}

// Capture slot `j` of the closure running in the frame at `fp` (its callee, CT1 cell 5).
OwnCapture(env: mut Env, fp: u64, j: u32): word.Value {
    h := HeapOf(mut *env.s)
    return OwnCaptureOf(&h, &*env.vs, fp, j)
}

// OwnCapture through `h` and `vs`: handles both inline captures and `>64` CaptureList blocks (CL7).
OwnCaptureOf(h: &elements.ObjectHeap, vs: &stack.VmStack, fp: u64, j: u32): word.Value {
    f := vs.ReadFrameCell(fp, stack.CellCallee)
    if !word.IsObject(f) {
        return word.Undefined
    }
    return closure.LoadCaptureAny(h.Cage(), h.Blocks(), word.RefIndex(f), j)
}

// The function object of CreateClosureAt: supports inline captures (`<= 64`) and overflow CaptureList (`> 64`),
// records owning realm id in `OffFunctionRealm` (+28), and preserves the HV1-clean lazy `.prototype` (+20).
NewClosure(env: mut Env, fp: u64, dest: u32, fn_index: u32, home: word.Value, spec: &ClosureHeader): vm.Error!word.Value {
    overflow := spec.n > Cast[int](closure.MaxInlineCaptures)
    lexical: u32 = if overflow { 1 } else { Trunc[u32](Cast[u64](spec.n)) }
    t := spec.t
    k := if t == cell.InstanceClassConstructor { lexical +% 1 } else { lexical }
    ctor := t == cell.InstanceFunction
    has_proto := ctor || t == cell.InstanceGeneratorFunction || t == cell.InstanceAsyncGeneratorFunction
    // Class evaluation installs the mandatory prototype after creating
    // the closure. Leave a slot next to name and length for that write.
    slots: u8 = if has_proto || t == cell.InstanceClassConstructor { 3 } else { 2 }
    root := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), slots, Trunc[u8](closure.FunctionInternalWords(k)), env.realm.Subspace(), 0))
    var sid := try env.ss.AddDataProperty(root, env.names.length, FnPropAttrs)
    sid = try env.ss.AddDataProperty(sid, env.names.name, FnPropAttrs)
    if has_proto {
        // 10.2.5 MakeConstructor 6 / 27.5.1.1: `prototype` is writable, not enumerable, not configurable.
        sid = try env.ss.AddDataProperty(sid, env.names.prototype, shape.AttrWritable)
    }
    // Copy capture descriptors into scratch before allocating heap objects.
    var sc := env.scratch.Sub() else {
        fail OutOfMemory
    }
    defer sc.Free()
    descs := sc.Slice[lumen.CaptureDesc](spec.n) else {
        fail OutOfMemory
    }
    for j in 0..spec.n {
        descs[j] = ClosureCaptureDescAt(&*env, fn_index, j) else {
            fail vm.RangeError
        }
    }
    rec := env.ss.GetShape(sid)
    init_cl := [home, word.Undefined]
    tcl := ReserveTopWith(env, &init_cl) else {
        fail OutOfMemory
    }
    defer Release(env, tcl)
    if overflow {
        vals := sc.Slice[word.Value](spec.n) else {
            fail OutOfMemory
        }
        var hc := HeapOf(mut *env.s)
        for j in 0..spec.n {
            vals[j] = CaptureOf(&hc, &*env.vs, fp, &descs[j])
        }
        list_idx := try closure.NewCaptureList(mut hc, vals[..])
        tcl.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(list_idx))
    }
    var h := HeapOf(mut *env.s)
    no_caps: [closure.MaxClassCaptures]word.Value = [word.Undefined; closure.MaxClassCaptures]
    home_w := tcl.Load(&*env.vs, 0)
    f := try closure.NewFunction(mut h, sid, &rec, fn_index, home_w, no_caps[..Cast[int](k)])
    size := closure.FunctionCellSize(k, u32(rec.inline_cap))
    words := u32(rec.internal_words)
    if !closure.InitFunctionRealm(mut h, f, size, k, env.realm.Id()) {
        fail vm.RangeError
    }
    name := if spec.info.name_atom == NoAtom || spec.info.name_atom == 0 { env.names.empty } else { spec.info.name_atom }
    if !h.InitValue(f, size, cell.InlineSlotOffset(words, 0), word.BoxInt32(i32(spec.info.length))) || !h.InitValue(f, size, cell.InlineSlotOffset(words, 1), AtomWord(name)) {
        fail vm.RangeError
    }
    if overflow {
        if !closure.InitCapture(mut h, f, size, 0, tcl.Load(&*env.vs, 1)) {
            fail vm.RangeError
        }
    } else {
        for j in 0..spec.n {
            v := CaptureOf(&h, &*env.vs, fp, &descs[j])
            if !closure.InitCapture(mut h, f, size, Trunc[u32](Cast[u64](j)), v) {
                fail vm.RangeError
            }
        }
    }
    fw := word.EncodeObject(f) else {
        fail vm.RangeError
    }
    if !ctor {
        if t == cell.InstanceAsyncFunction || t == cell.InstanceGeneratorFunction || t == cell.InstanceAsyncGeneratorFunction {
            return SetupSpecialFunctionClosure(env, fw, t, size, words)
        }
        return fw
    }
    // Defer `.prototype` object allocation until first read/define/construct (`10.2.5 MakeConstructor`).
    // Inline slot 2 stays `word.Undefined` (a valid JS value, 100% HV1-clean and moving-GC-safe); the lazy bit
    // lives in the unused high 32 bits of raw `OffFunctionIndex` (`OffFunctionFlags`), preserving exact slot order
    // (`length`, `name`, `prototype`) and attributes (`AttrWritable`).
    _ = dest
    if !h.StoreRaw64(f, size, closure.OffFunctionIndex, u64(fn_index) | LazyProtoFlagMask) {
        fail vm.RangeError
    }
    return fw
}

// A method receives its own home during definition. Only an arrow can
// require the enclosing frame's callee when creating a closure.
InheritsHomeObject(kind: lumen.FunctionKind, flags: u16): bool {
    arrow := kind == lumen.FunctionKind.Arrow || kind == lumen.FunctionKind.AsyncArrow
    return arrow && (flags & lumen.FlagNeedsHomeObject) != 0
}

/// True if Helios can create this closure from its explicit captures alone.
export ClosureKindSupported(kind: lumen.FunctionKind, flags: u16): bool {
    t := ClosureType(kind) else { return false }
    return t != cell.InstanceClassConstructor && !InheritsHomeObject(kind, flags)
}

/// Creates a closure for verified function `fn_index` from explicit inline capture words,
/// bypassing Lumen parent-frame register reads so Helios can promote `Op.CreateClosure` natively with full CS38 rooting.
export CreateClosureWithCaptures(env: mut Env, fn_index: u32, caps: []word.Value): word.Value {
    spec := ClosureHeaderOf(&*env, fn_index) else {
        return InternalIn(env)
    }
    if spec.t == cell.InstanceClassConstructor || spec.lexical_home || spec.n != caps.Len() || spec.n > Cast[int](closure.MaxInlineCaptures) {
        return InternalIn(env)
    }
    return NewClosureWithCaptures(env, fn_index, &spec, caps) else err {
        Fault(env, err)
    }
}

NewClosureWithCaptures(env: mut Env, fn_index: u32, spec: &ClosureHeader, caps: []word.Value): vm.Error!word.Value {
    // Pin all capture words on `env.vs` before any heap/shape allocation (`CS38` moving-GC soundness).
    tcl := ReserveTopWith(env, caps) else {
        fail OutOfMemory
    }
    defer Release(env, tcl)
    k: u32 = Trunc[u32](Cast[u64](spec.n))
    t := spec.t
    ctor := t == cell.InstanceFunction
    has_proto := ctor || t == cell.InstanceGeneratorFunction || t == cell.InstanceAsyncGeneratorFunction
    slots: u8 = if has_proto { 3 } else { 2 }
    root := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), slots, Trunc[u8](closure.FunctionInternalWords(k)), env.realm.Subspace(), 0))
    var sid := try env.ss.AddDataProperty(root, env.names.length, FnPropAttrs)
    sid = try env.ss.AddDataProperty(sid, env.names.name, FnPropAttrs)
    if has_proto {
        sid = try env.ss.AddDataProperty(sid, env.names.prototype, shape.AttrWritable)
    }
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    no_caps: [closure.MaxInlineCaptures]word.Value = [word.Undefined; closure.MaxInlineCaptures]
    f := try closure.NewFunction(mut h, sid, &rec, fn_index, word.Undefined, no_caps[..Cast[int](k)])
    size := closure.FunctionCellSize(k, u32(rec.inline_cap))
    words := u32(rec.internal_words)
    if !closure.InitFunctionRealm(mut h, f, size, k, env.realm.Id()) {
        fail vm.RangeError
    }
    name := if spec.info.name_atom == NoAtom || spec.info.name_atom == 0 { env.names.empty } else { spec.info.name_atom }
    if !h.InitValue(f, size, cell.InlineSlotOffset(words, 0), word.BoxInt32(i32(spec.info.length))) || !h.InitValue(f, size, cell.InlineSlotOffset(words, 1), AtomWord(name)) {
        fail vm.RangeError
    }
    for j in 0..spec.n {
        v := tcl.Load(&*env.vs, Cast[u64](j))
        if !closure.InitCapture(mut h, f, size, Trunc[u32](Cast[u64](j)), v) {
            fail vm.RangeError
        }
    }
    fw := word.EncodeObject(f) else {
        fail vm.RangeError
    }
    if !ctor {
        if t == cell.InstanceAsyncFunction || t == cell.InstanceGeneratorFunction || t == cell.InstanceAsyncGeneratorFunction {
            return SetupSpecialFunctionClosure(env, fw, t, size, words)
        }
        return fw
    }
    if !h.StoreRaw64(f, size, closure.OffFunctionIndex, u64(fn_index) | LazyProtoFlagMask) {
        fail vm.RangeError
    }
    return fw
}
