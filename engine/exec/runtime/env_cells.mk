// Why: lexical closure cells, array literal allocation, rest-parameter construction, and
// dense switch tables require Env heap access or image table lookups.
// What: NewArrayIn, SwitchCase, SwitchDefault, SwitchFind, SwitchCaseAt, plus internal
// closure cell, TDZ, rest-array, and message-throw helpers.
// How: allocates closure cells before reading initial values, enforces TDZ checks on
// checked loads/stores, and decodes switch constant blobs from trusted images.

import oct_base.bits
import oct_front.lumen
import oct_heap.halo
import oct_heap.stack
import oct_heap.word
import oct_object.closure
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape

/// `NewCell d, s`: a new cell holding register `src` of the frame at `fp` (the TDZ special or the binding's first
/// value), as its capture word. The cell is allocated first and the value read from its register after.
NewCellIn(env: mut Env, fp: u64, src: u32): word.Value {
    var h := HeapOf(mut *env.s)
    c := closure.NewCell(mut h, word.Undefined) else err {
        return Fault(env, err)
    }
    if !closure.InitCell(mut h, c, env.vs.ReadReg(fp, src)) {
        return InternalIn(env)
    }
    return closure.CellCapture(c)
}

/// The value of the cell whose capture word is `c`; with `checked`, a ReferenceError while it is in its TDZ.
LoadCellIn(env: mut Env, c: word.Value, checked: bool): word.Value {
    if !word.IsObject(c) {
        return InternalIn(env)
    }
    c_r := elements.PushWordRoot(env.root_scope, c)
    defer c_r.Pop()
    h := HeapOf(mut *env.s)
    v := closure.LoadCell(&h, closure.CaptureCell(c_r.Get()))
    if checked && closure.IsTdz(v) {
        return ThrowIn(env, ErrorKind.ReferenceError, "Cannot access a binding before initialization")
    }
    return v
}

/// Stores `v` into the cell whose capture word is `c`; with `checked`, a ReferenceError while it is in its TDZ.
/// Undefined, or a sentinel.
StoreCellIn(env: mut Env, c: word.Value, v: word.Value, checked: bool): word.Value {
    c_r := elements.PushWordRoot(env.root_scope, c)
    defer c_r.Pop()
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    if checked {
        old := LoadCellIn(env, c_r.Get(), true)
        if word.IsSentinel(old) {
            return old
        }
    } else if !word.IsObject(c_r.Get()) {
        return InternalIn(env)
    }
    var h := HeapOf(mut *env.s)
    if !closure.StoreCell(mut h, closure.CaptureCell(c_r.Get()), v_r.Get()) {
        return InternalIn(env)
    }
    return word.Undefined
}

/// `LdCapture d, n`: capture slot `n` of the closure running in the frame at `fp`, a captured value.
LdCaptureAt(env: mut Env, fp: u64, n: u32): word.Value {
    return OwnCapture(env, fp, n)
}

// ECMA-262 13.2.4.2 Runtime Semantics: Evaluation, ArrayLiteral (sec-array-initializer-runtime-semantics-evaluation)
/// `NewArrayFromRun d, elems`: a new Array of the current realm holding the run's `count` registers from `first`, in
/// order (the elision-free, spread-free literal Lumen emits this for). The Array waits in `d` while its elements are
/// defined; Lumen allocates `d` before the run (gen_literal.mk), so `d` is never one of a non-empty run's registers.
ArrayFromRunAt(env: mut Env, fp: u64, d: u32, first: u32, count: u32): word.Value {
    if count > 0 && d >= first && d - first < count {
        return InternalIn(env)
    }
    // 1. Let array be ! ArrayCreate(0).
    arr := NewArrayIn(env)
    if word.IsSentinel(arr) {
        return arr
    }
    env.vs.WriteReg(fp, d, arr)
    // 2. Perform ? ArrayAccumulation of ElementList with arguments array and 0: each element's
    // CreateDataPropertyOrThrow(array, ! ToString(nextIndex), initValue).
    for i in 0..count {
        r := GenericDefineKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(Cast[i32](i)), env.vs.ReadReg(fp, first +% i))
        if word.IsSentinel(r) {
            return r
        }
    }
    // 3. Return array.
    return env.vs.ReadReg(fp, d)
}

// ECMA-262 10.4.2.2 ArrayCreate (sec-arraycreate)
/// A new empty Array of the current realm (the interned root of %Array.prototype%, S9), or a sentinel.
export NewArrayIn(env: mut Env): word.Value {
    sid := EmptyArrayShape(env) else err {
        return Fault(env, err)
    }
    // An empty array has no overflow or elements store, and one internal
    // word containing its tagged length. The initial kind is PackedInt32.
    body := [u64(0), word.BoxInt32(0)]
    if fresh := TryFreshObject(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx, sid, &body) {
        return fresh
    }
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    a := exotic.ArrayCreate(mut h, sid, &rec, 0) else err {
        return Fault(env, err)
    }
    return word.EncodeObjectUnchecked(a)
}

/// The root shape key of an Array of the current realm: %Array.prototype%, one internal word (`length`, E10).
ArrayRootKey(env: &Env): shape.RootShapeKey {
    return shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto), 0, 1, env.realm.Subspace(), 0)
}

/// `CheckTdz s, k` (03 LB2): a ReferenceError naming binding `k` while `s` holds the TDZ special (ECMA-262 9.1.1.1.6
/// GetBindingValue step 3), else undefined.
CheckTdzIn(env: mut Env, s: word.Value, k: u32): word.Value {
    if closure.IsTdz(s) {
        return ThrowNamed(env, ErrorKind.ReferenceError, k, " is not initialized")
    }
    return word.Undefined
}

// ECMA-262 14.3.1.2 LexicalBinding evaluation (sec-let-and-const-declarations-runtime-semantics-evaluation) for a
// binding of the script scope, which 16.1.7 step 15.b created uninitialized.
/// `InitGlobalLexical k, v`: initializes script-scope binding `k` to `v` (InitializeReferencedBinding).
InitGlobalLexicalIn(env: mut Env, k: u32, v: word.Value): word.Value {
    // 9.1.1.4.4 InitializeBinding step 2 over the declarative record (9.1.1.1.4): the binding's value becomes `v`.
    young := halo.NamesNursery(&*env.s.bt, v)
    done := env.realm.InitializeScriptLexical(k, v, CellShapeOf(&*env, v), NoEpoch) else err {
        return Fault(env, err)
    }
    slot := done else {
        // Lumen emits one InitGlobalLexical per binding its DeclareGlobals declared, so only a corrupt image
        // initializes a binding twice or one never declared (G1: an internal error).
        return InternalIn(env)
    }
    if young {
        env.trusted_rem.Add(RangeScriptScope, slot)
    }
    return word.Undefined
}

// ECMA-262 8.6.3 IteratorBindingInitialization (sec-runtime-semantics-iteratorbindinginitialization)
// BindingRestElement, over 10.2.11 step 26's iterator of the arguments list (CreateListIteratorRecord), of which the formals before the
// rest element took the first `from`.
/// `CreateRest d, mode`: a new Array of the current realm holding the running frame's arguments from index `from`
/// (Lumen's immediate, the rest element's position among the formals, gen_body.mk's BindFormals) on, in order.
/// Lumen's `d` is the rest element's own parameter register, which is argument `from`'s cell: that argument is read
/// before the Array goes into `d`, and the Array then waits there, rooted, while each element is stored (C9 Q1's
/// rule: no value word is held across a call that may collect). Any other overlap of `d` with the rest arguments only
/// a corrupt image has (G1: an internal error).
CreateRestAt(env: mut Env, fp: u64, d: u32, from: i32): word.Value {
    e := env.code.GetFunction(stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))) else {
        return InternalIn(env)
    }
    arity := e.Arity()
    regs := e.Regs()
    argc := Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc))
    if from < 0 || ClobbersLaterArg(d, Cast[u32](from), argc, arity) {
        return InternalIn(env)
    }
    start := Cast[u32](from)
    // 1. Let lhs be ResolveBinding(...): register `d`. 2. Let A be ! ArrayCreate(0). 3. Let n be 0.
    arr := NewArrayIn(env)
    if word.IsSentinel(arr) || start >= argc {
        // 4.c. next is DONE at once (no argument past the formals): InitializeReferencedBinding(lhs, A), Perform's
        // write to `d` (or the throw of ArrayCreate's allocation).
        return arr
    }
    first := env.vs.ReadFrameCell(fp, ArgCell(arity, regs, start))
    env.vs.WriteReg(fp, d, arr)
    // 4.a-b. next is IteratorStepValue of the list: argument `from`, then each later one. 4.d. Perform !
    // CreateDataPropertyOrThrow(A, ! ToString(n), next). 4.e. Set n to n + 1.
    r := RestAppendIn(env, fp, d, 0, first)
    if word.IsSentinel(r) {
        return r
    }
    for i in start +% 1..argc {
        r2 := RestAppendIn(env, fp, d, i - start, env.vs.ReadFrameCell(fp, ArgCell(arity, regs, i)))
        if word.IsSentinel(r2) {
            return r2
        }
    }
    // 4.c.ii. next is DONE: InitializeReferencedBinding(lhs, A), Perform's write of A to `d`.
    return env.vs.ReadReg(fp, d)
}

// True when register `d` is the cell of an argument after `from` that the rest Array still has to read: register
// i + 1 is argument i's cell for i below A (CT1: cells 8 on are registers 1 to A).
ClobbersLaterArg(d: u32, from: u32, argc: u32, arity: u16): bool {
    return d > from +% 1 && d <= u32(arity) && d <= argc
}

/// The frame cell of argument `i` of a Lumen frame whose function has A `arity` and R `regs`, its prologue run: cells
/// 8 on below A, the overflow area past the R registers above it (CT1).
// OCT: arguments.mk's FrameArg spells the same cell through `mut Env`, which oct_lint counts as a collection point
// (CS38); this read takes the VM stack alone (coordinator delta: FrameArg could use it).
ArgCell(arity: u16, regs: u16, i: u32): u64 {
    return if i < u32(arity) { stack.CellArgsBase +% u64(i) } else { stack.CellArgsBase +% u64(regs) +% u64(i) }
}

// 4.d of CreateRestAt: element `n` of the Array in register `d` becomes `v`. The Array is fresh, extensible, with a
// writable `length` and no element past `n`, so the store is the array fast path of [[DefineOwnProperty]] (10.4.2.1
// step 2) with no descriptor to validate. Undefined, or a sentinel.
RestAppendIn(env: mut Env, fp: u64, d: u32, n: u32, v: word.Value): word.Value {
    // The heap is made in the store's own call, so `v` crosses no allocation before the store has it.
    _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(env.vs.ReadReg(fp, d)), n, v, true) else err {
        return Fault(env, err)
    }
    return word.Undefined
}

/// The message of id `m` of a ThrowConstAssign, ThrowTypeError or ThrowReferenceError (03 2.3's `m Index`): Lumen's
/// message table (gen_name.mk; ScriptLimits' `messages`, verified by LV7).
MessageText(m: u32): str {
    if m == lumen.MsgConstAssign {
        return "Assignment to constant variable."
    }
    if m == lumen.MsgCallTarget {
        return "Invalid left-hand side in assignment"
    }
    if m == lumen.MsgDeleteSuper {
        return "Unsupported reference to 'super'"
    }
    if m == lumen.MsgYieldStarNoThrow {
        return "The iterator does not provide a 'throw' method."
    }
    return ""
}

// ECMA-262 9.1.1.1.5 SetMutableBinding (sec-declarative-environment-records-setmutablebinding-n-v-s)
// Step 5 for a `const` binding (ThrowConstAssign: CreateImmutableBinding(N, true) makes it strict, so the assignment throws in
// every mode), and the other throws Lumen lowers to a message (ThrowTypeError, ThrowReferenceError).
/// Throws an error of `kind` whose message is message `m`: EXC with the error pending.
ThrowMessageIn(env: mut Env, kind: ErrorKind, m: u32): word.Value {
    // 5.b. Else, if S is true, throw a TypeError exception (the kind the op names).
    return ThrowIn(env, kind, MessageText(m))
}

// ECMA-262 9.1.1.3.1 BindThisValue (sec-bindthisvalue)
// For `BindThis d, s` in a derived constructor, whose `this`
// register `d` holds the TDZ special until it is bound (03 1.5: `this` is uninitialised until `super()` returns).
/// `this` bound to `v` while `cur`, the register's value, is still unbound: `v` itself, which Perform writes to `d`;
/// else EXC with a ReferenceError pending. Ray's fallback binds the unbound case itself, so the environment performs
/// only the throw.
BindThisIn(env: mut Env, cur: word.Value, v: word.Value): word.Value {
    // 1. Assert: envRec.[[ThisBindingStatus]] is not lexical (LV8: BindThis only in derived constructors).
    // 2. If envRec.[[ThisBindingStatus]] is initialized, throw a ReferenceError exception.
    if !closure.IsTdz(cur) {
        return ThrowIn(env, ErrorKind.ReferenceError, "Super constructor may only be called once")
    }
    // 3. Set envRec.[[ThisValue]] to V. 4. Set envRec.[[ThisBindingStatus]] to initialized. 5. Return unused.
    return v
}

/// Bytes of one case of a switch table's payload (oct_front.lumen's EncodeSwitchCases): is_str (u8), key (u32: an
/// int32's bits or an agent atom id), target pc (u32, absolute: Lumen patches it after relaxation).
const SwitchCaseBytes: int = 9

/// One case of a switch table: its key's bits and its target pc.
export struct SwitchCase {
    export key: u32
    export target: u32
}

/// The default target pc of switch table constant `k` of verified image `img` (SwitchInt, SwitchStr and
/// SwitchCompletion's `k Const(switch table)`, 03 2.3: the constant's `a` field); none for a constant that is no
/// switch table, which only a corrupt image names (G1).
export SwitchDefault(img: []u8, k: u32): ?u32 {
    d := ConstField(RayRt.Consts(img), k, lumen.ConstTag.SwitchTable)
    if d == NoAtom {
        return none
    }
    return some(d)
}

/// The target pc of the first case of switch table constant `k` of `img` whose key is `key`, in source order (ECMA-262
/// 14.12.2 CaseBlockEvaluation: the first selected clause; Lumen keeps a repeated key's first case); none when no
/// case has it. O(cases), as Lumen's tables keep source order (coordinator delta: a sorted or dense table).
export SwitchFind(img: []u8, k: u32, key: u32): ?u32 {
    blob := ConstBlob(img, k) else {
        return none
    }
    var at := 0
    for at + SwitchCaseBytes <= blob.Len() {
        ck := bits.ReadU32LE(blob, at + 1) else {
            return none
        }
        if ck == key {
            return bits.ReadU32LE(blob, at + 5)
        }
        at += SwitchCaseBytes
    }
    return none
}

/// Case `i` of switch table constant `k` of `img`; none past its last case.
export SwitchCaseAt(img: []u8, k: u32, i: u32): ?SwitchCase {
    blob := ConstBlob(img, k) else {
        return none
    }
    at := Cast[int](i) * SwitchCaseBytes
    key := bits.ReadU32LE(blob, at + 1) else {
        return none
    }
    target := bits.ReadU32LE(blob, at + 5) else {
        return none
    }
    return some(SwitchCase(key: key, target: target))
}

// ECMA-262 14.12.2 CaseBlockEvaluation (sec-runtime-semantics-caseblockevaluation)
// Over a SwitchStr table, whose case
// selectors are String constants (agent atoms), for a String `input` that Ray's fallback found identical to no case.
/// Goes on at the first case whose atom's String has `input`'s code units, else at the default.
SwitchStrAt(env: mut Env, fp: u64, x: &Exited): Resume {
    k := Trunc[u32](x.ins.operands[1].val)
    var i: u32 = 0
    for {
        // One case per turn, its image borrow ending before the comparison takes the environment.
        c := SwitchCaseIn(&*env, fp, k, i) else {
            break
        }
        i += 1
        // 14.12.3 CaseClauseIsSelected step 4: Return IsStrictlyEqual(input, clauseSelector). The input is read from
        // its register for each comparison, which may flatten a rope.
        eq := IsStrictlyEqual(env, In(&*env, fp, x, 0), word.EncodeStringUnchecked(c.key))
        if word.IsSentinel(eq) {
            return Resume(fp: fp, pc: x.ins.pc, raise: eq)
        }
        if eq == word.True {
            return Resume(fp: fp, pc: c.target, raise: word.Undefined)
        }
    }
    // No clause is selected: the default clause, or past the switch, which is then the table's default.
    if d := SwitchDefaultIn(&*env, fp, k) {
        return Resume(fp: fp, pc: d, raise: word.Undefined)
    }
    return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
}

// Case `i` of switch table `k` of the frame at `fp`'s image; none past the last.
SwitchCaseIn(env: &Env, fp: u64, k: u32, i: u32): ?SwitchCase {
    img := FrameImage(&*env.code, &*env.vs, fp) else {
        return none
    }
    return SwitchCaseAt(img.Bytes(), k, i)
}

// The default target of switch table `k` of the frame at `fp`'s image.
SwitchDefaultIn(env: &Env, fp: u64, k: u32): ?u32 {
    img := FrameImage(&*env.code, &*env.vs, fp) else {
        return none
    }
    return SwitchDefault(img.Bytes(), k)
}
