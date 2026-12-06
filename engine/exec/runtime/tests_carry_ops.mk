// Why: switch table decoding, rest-parameter array building, and runtime message throws
// must match bytecode constant formats and realm error prototypes.
// What: unit tests for SwitchDefault/Find/CaseAt, rest-array creation, and error throws.
// How: builds synthetic Lumen switch images and VM frames in a test arena and asserts
// case lookup order, overflow arg gathering, and realm Error prototypes.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import oct_object.closure
import oct_object.realm
import oct_object.string

test "RT1a: a switch table's default, its cases in order, the first of a repeated key, none for another constant" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var cb := lumen.CodeBuilder.New(&a, lumen.FunctionKind.Normal, 0)
    cb.SetRegisters(1, 1)
    cases := [
        lumen.SwitchCase(is_str: false, int_key: 5, str_atom: 0, target_pc: 10),
        lumen.SwitchCase(is_str: false, int_key: -3, str_atom: 0, target_pc: 20),
        lumen.SwitchCase(is_str: false, int_key: 5, str_atom: 0, target_pc: 30),
    ]
    kt := cb.consts.AddSwitchTable(&a, 40, cases[..]).Must()
    ki := cb.consts.AddInt32(5).Must()
    _ = cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    rec := cb.Build().Must()
    img := lumen.WriteImage(&a, &rec).Must()

    Assert(SwitchDefault(img, kt).Must() == 40)
    // The first case with the key, in source order (14.12.2); a key no case has finds none.
    Assert(SwitchFind(img, kt, 5).Must() == 10)
    Assert(SwitchFind(img, kt, 0xFFFF_FFFD).Must() == 20)
    Assert(SwitchFind(img, kt, 7).IsNone())
    c := SwitchCaseAt(img, kt, 1).Must()
    Assert(c.key == 0xFFFF_FFFD && c.target == 20)
    Assert(SwitchCaseAt(img, kt, 2).Must().target == 30 && SwitchCaseAt(img, kt, 3).IsNone())
    // A constant that is no switch table, or an index past the pool, has no default (G1: the fallback fails it).
    Assert(SwitchDefault(img, ki).IsNone() && SwitchDefault(img, 9).IsNone())
}

/// The length and elements 0 to 2 of Array `arr` (each Undefined past its length) match `n` and `want`.
ArrayIs(env: mut Env, arr: word.Value, n: i32, want: []word.Value): bool {
    if !word.IsObject(arr) || GenericGetNamed(env, arr, env.names.length) != word.BoxInt32(n) {
        return false
    }
    for i in 0..want.Len() {
        if GenericGetKeyed(env, arr, word.BoxInt32(Cast[i32](i))) != want[i] {
            return false
        }
    }
    return true
}

/// Pushes a frame of the fixture's Lumen function (A = 2) with arguments 10, 20, ... (`argc` of them) and runs its
/// prologue; its base, or none when the push is refused.
PushTestFrame(env: mut Env, argc: u32): ?u64 {
    e := env.code.GetFunction(TestRayIndex) else {
        return none
    }
    f := CallFrame(fn_index: TestRayIndex, arity: e.Arity(), regs: e.Regs(), argc: argc, return_state: 0, callee: word.Undefined, new_target: word.Undefined, this: word.Undefined, realm: env.s.agent_cx.realm)
    fp := env.s.agent_cx.vm_sp
    var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return none
    }
    if PushFrame(mut h, mut *env.vs, &f) != word.Undefined {
        return none
    }
    for i in 0..argc {
        env.vs.WriteFrameCell(fp, stack.CellArgsBase + u64(i), word.BoxInt32(Cast[i32](i + 1) * 10))
    }
    Prologue(mut *env.vs, fp, f.arity, f.regs, argc)
    return some(fp)
}

/// `CreateRest d, mode` of `function (a, ...r)`: `d` is register 2 (argument 1's cell, overwritten only after it is
/// read), `from` 1; the arguments past A come from the overflow area.
RestBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    u := word.Undefined
    counts: [4]u32 = [4, 2, 1, 0]
    for argc in counts {
        fp := PushTestFrame(env, argc) else {
            ck.That(false)
            return
        }
        r := CreateRestAt(env, fp, 2, 1)
        // The Array also waits in `d` (rooted), which Perform overwrites with the same word.
        ck.That(r == env.vs.ReadReg(fp, 2) || argc <= 1)
        want := [word.BoxInt32(20), word.BoxInt32(30), word.BoxInt32(40)]
        n: i32 = if argc > 1 { Cast[i32](argc) - 1 } else { 0 }
        got := if argc == 4 { want[..] } else if argc == 2 { want[0..1] } else { want[0..0] }
        ck.That(ArrayIs(env, r, n, got))
        ck.That(GenericGetKeyed(env, r, word.BoxInt32(n)) == u)
        // A rest Array of the current realm: its prototype is %Array.prototype%.
        ck.That(GetPrototypeOf(env, word.RefIndex(r)) == env.realm.GetIntrinsic(realm.IntrinsicId.ArrayProto))
        // `from` 0 with `d` register 2: argument 1's cell would be overwritten before it is read (G1).
        if argc == 4 {
            ck.That(CreateRestAt(env, fp, 2, 0) == word.Exc && IsInternal(env.s.agent_cx.pending))
            env.s.agent_cx.pending = u
            ck.That(CreateRestAt(env, fp, 1, -1) == word.Exc)
            env.s.agent_cx.pending = u
        }
        _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
    }
}

test "RT1a: CreateRest makes the Array of the arguments past the formals, from the frame's cells and overflow" (sys: &System) {
    Assert(WithEnv(sys, RestBody).Must())
}

/// The message throws (03 2.3's `m Index`) and BindThis's throw: Error objects of the current realm.
ThrowsBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    // ThrowConstAssign: a TypeError with message MsgConstAssign's text (9.1.1.1.5 step 5.b).
    ck.That(ThrowMessageIn(env, ErrorKind.TypeError, lumen.MsgConstAssign) == word.Exc)
    ck.That(IsErrorOf(env, realm.IntrinsicId.TypeErrorProto) && PendingMessageIs(env, "Assignment to constant variable."))
    ck.That(ThrowMessageIn(env, ErrorKind.ReferenceError, lumen.MsgConstAssign) == word.Exc)
    ck.That(IsErrorOf(env, realm.IntrinsicId.ReferenceErrorProto))
    env.s.agent_cx.pending = word.Undefined
    // BindThis (9.1.1.3.1): an unbound `this` (the TDZ special) takes the value; a bound one throws a ReferenceError.
    v := word.BoxInt32(7)
    ck.That(BindThisIn(env, closure.TdzSpecial, v) == v && env.s.agent_cx.pending == word.Undefined)
    ck.That(BindThisIn(env, word.BoxInt32(1), v) == word.Exc && IsErrorOf(env, realm.IntrinsicId.ReferenceErrorProto))
    ck.That(BindThisIn(env, word.Undefined, v) == word.Exc)
    env.s.agent_cx.pending = word.Undefined
}

test "RT1a: the message throws and BindThis's throw are Error objects of the current realm" (sys: &System) {
    Assert(WithEnv(sys, ThrowsBody).Must())
}
