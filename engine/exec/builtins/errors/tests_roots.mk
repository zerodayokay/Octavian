// Why: Verifies that error builtins reload heap values from frame temporaries after moving-GC root rewrites.
// What: Four `test` blocks testing `Error.prototype.toString`, `Error` constructor, `Error.prototype.stack` getter, and `Error.captureStackTrace`.
// How: Triggers `runtime.RewriteRoots` inside user `toString` callbacks to detect any stale unrooted locals.

import builtins.object
import oct_heap.word
import oct_object.cell
import oct_object.string
import runtime

/// The natives of these tests: Error, Error.prototype.toString, the mover, Error.prototype.stack getter,
/// and Error.captureStackTrace.
const RootNatives: [5]runtime.NativeFn = [ErrorNative, ErrorToStringNative, CbMove, ErrorStackGetterNative, CaptureStackTraceNative]

/// Property `name` of `o` through the generic path (undefined when absent or unreadable).
Prop(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    atom := object.Atom(env, name) else {
        return word.Undefined
    }
    return runtime.GenericGetNamed(env, o, atom)
}

/// Sets `o.name = v` through the generic path.
SetProp(env: mut runtime.Env, o: word.Value, name: str, v: word.Value): bool {
    atom := object.Atom(env, name) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, o, atom, v))
}

/// Native 2: a `toString` that moves its function's `from` to its `to` across every root, or every Error object to
/// `to` when `from` is absent; it records the cells moved in `moved` and returns the String "m".
CbMove(env: mut runtime.Env, fp: u64): word.Value {
    to := Prop(env, runtime.CalleeArg(&*env, fp), "to")
    from := Prop(env, runtime.CalleeArg(&*env, fp), "from")
    n := if word.IsUndefined(from) { runtime.RewriteInstances(env, cell.InstanceError, to) } else { runtime.RewriteRoots(env, from, to) }
    _ = SetProp(env, runtime.CalleeArg(&*env, fp), "moved", word.BoxInt32(Trunc[i32](n)))
    return object.Str(env, "m") else { word.Exc }
}

/// An object whose `toString` is the mover, set to move `from` (undefined: every Error object) to `to`.
Mover(env: mut runtime.Env, from: word.Value, to: word.Value): word.Value {
    m := object.NativeFunction(env, 2, false) else {
        return word.Undefined
    }
    o := object.NewObj(env) else {
        return word.Undefined
    }
    if !word.IsUndefined(from) {
        _ = SetProp(env, m, "from", from)
    }
    _ = SetProp(env, m, "to", to)
    _ = SetProp(env, o, "toString", m)
    _ = SetProp(env, o, "mover", m)
    return o
}

/// True when the mover of `o` rewrote at least one cell.
Moved(env: mut runtime.Env, o: word.Value): bool {
    n := Prop(env, Prop(env, o, "mover"), "moved")
    return word.IsInt32(n) && word.UnboxInt32(n) > 0
}

/// Error.prototype.toString keeps the name String while the message converts: the name moves from "Foo" to "Bar"
/// during the message's ToString, so the result must name "Bar" (a stale local reads "Foo").
ToStringMoves(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    foo := object.Str(env, "Foo") else { word.Undefined }
    bar := object.Str(env, "Bar") else { word.Undefined }
    o := object.NewObj(env) else { word.Undefined }
    msg := Mover(env, foo, bar)
    ck.That(SetProp(env, o, "name", foo) && SetProp(env, o, "message", msg))
    r := object.CallNative(env, 1, o, object.NoValues[..])
    ck.That(Moved(env, msg) && object.IsStr(env, r, "Bar: m"))
}

test "L-367: Error.prototype.toString reads its name from its temporaries after a root rewrite" (sys: &System) {
    Assert(try object.WithEnv(sys, RootNatives[..], ToStringMoves))
}

/// The Error constructor keeps the error it made while the message converts: the error moves to a plain object
/// during the message's ToString, so `message` must be defined on that object and the call must return it.
ConstructMoves(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    to := object.NewObj(env) else { word.Undefined }
    msg := Mover(env, word.Undefined, to)
    e := object.CallNative(env, 0, word.Undefined, [msg][..])
    ck.That(Moved(env, msg) && e == to)
    ck.That(object.IsStr(env, Prop(env, to, "message"), "m"))
}

test "L-367: the Error constructor reads its error from its temporaries after a root rewrite" (sys: &System) {
    Assert(try object.WithEnv(sys, RootNatives[..], ConstructMoves))
}

/// Error.prototype.stack getter keeps its Error object and name String while the message converts: the name moves
/// from "Foo" to "Bar" during message.toString(), so the result must name "Bar: m".
StackGetterMoves(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    foo := object.Str(env, "Foo") else { word.Undefined }
    bar := object.Str(env, "Bar") else { word.Undefined }
    e := object.CallNative(env, 0, word.Undefined, object.NoValues[..])
    t := runtime.ReserveTopWith(env, [e, foo, bar][..]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    msg := Mover(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 2))
    ck.That(SetProp(env, t.Load(&*env.vs, 0), "name", t.Load(&*env.vs, 1)) && SetProp(env, t.Load(&*env.vs, 0), "message", msg))
    r := object.CallNative(env, 3, t.Load(&*env.vs, 0), object.NoValues[..])
    ck.That(Moved(env, msg) && object.IsStr(env, r, "Bar: m"))
}

test "L-367: Error.prototype.stack getter reads its error and name from temporaries after a root rewrite" (sys: &System) {
    Assert(try object.WithEnv(sys, RootNatives[..], StackGetterMoves))
}

/// Error.captureStackTrace keeps its target and name String while message converts: the name moves from "Foo" to
/// "Bar" during message.toString(), so `stack` defined on target must start with "Bar: m".
CaptureStackMoves(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    foo := object.Str(env, "Foo") else { word.Undefined }
    bar := object.Str(env, "Bar") else { word.Undefined }
    o := object.NewObj(env) else { word.Undefined }
    t := runtime.ReserveTopWith(env, [o, foo, bar][..]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    msg := Mover(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 2))
    ck.That(SetProp(env, t.Load(&*env.vs, 0), "name", t.Load(&*env.vs, 1)) && SetProp(env, t.Load(&*env.vs, 0), "message", msg))
    res := object.CallNative(env, 4, word.Undefined, [t.Load(&*env.vs, 0)][..])
    ck.That(res == word.Undefined && Moved(env, msg) && object.IsStr(env, Prop(env, t.Load(&*env.vs, 0), "stack"), "Bar: m"))
}

test "L-367: Error.captureStackTrace reads its target and name from temporaries after a root rewrite" (sys: &System) {
    Assert(try object.WithEnv(sys, RootNatives[..], CaptureStackMoves))
}
