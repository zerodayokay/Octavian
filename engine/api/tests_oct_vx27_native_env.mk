// regression: the bulk native-env helpers Velox's `ssrTpl` reads its template parts with
// (`api/native_env_objects.mk`). `NativePackedArrayCopyInEnv` hands back exactly the words the per-element
// `NativePackedArrayAtInEnv` reads, for every packed lattice kind, and refuses holey, sparse, Proxy, non-array and
// over-capacity inputs. `NativeStringViewBytesInEnv` borrows only strings carrying the exact valid-UTF-8 flag and copies
// the rest with lone surrogates replaced by U+FFFD. `NativeBoxUtf8BytesInEnv` round-trips ASCII (short and past one
// SIMD block) and multi-byte UTF-8, flags what it validated, and throws a TypeError for malformed bytes, surrogate
// forms included.

import oct_heap.word

// The copy buffer `__vx27_copy` offers: arrays longer than this must be refused, never truncated.
const Vx27CopyCap: int = 8

// What the reading host functions return.
const Vx27Refused: i32 = -1
const Vx27Mismatch: i32 = -2
const Vx27ViewBorrowed: i32 = 1
const Vx27ViewCopied: i32 = 2

// The byte strings `__vx27_box(k)` boxes, by `k`.
const Vx27BoxAscii: i32 = 0
const Vx27BoxUtf8: i32 = 1
const Vx27BoxBadLead: i32 = 2
const Vx27BoxSurrogate: i32 = 3
const Vx27BoxOverlong: i32 = 4
const Vx27BoxTruncated: i32 = 5
const Vx27BoxLongAscii: i32 = 6
const Vx27BoxLongTail: i32 = 7

const Vx27AsciiBytes: []u8 = [0x61, 0x62, 0x63]
// "é🚀": a two-byte and a four-byte sequence.
const Vx27Utf8Bytes: []u8 = [0xC3, 0xA9, 0xF0, 0x9F, 0x9A, 0x80]
const Vx27BadLeadBytes: []u8 = [0xFF, 0x41]
// U+D800 in its CESU-8 / WTF-8 form: WTF-8 admits it, strict UTF-8 must not.
const Vx27SurrogateBytes: []u8 = [0xED, 0xA0, 0x80]
// U+0000 encoded in two bytes.
const Vx27OverlongBytes: []u8 = [0xC0, 0x80]
// The first two bytes of the three-byte "€".
const Vx27TruncatedBytes: []u8 = [0xE2, 0x82]
// Bytes of the long cases: forty 'x', then (long tail only) a trailing "é" past the first SIMD blocks.
const Vx27LongRun: int = 40
const Vx27LongByte: u8 = 0x78
const Vx27TailBytes: []u8 = [0xC3, 0xA9]

const Vx27Js: str = """
    const holey = [1, , 3];
    const sparse = [1, 2, 3];
    sparse[100000] = 4;
    const deleted = [1, 2, 3];
    delete deleted[1];
    const copies = [
        __vx27_copy([1, 2, 3]),
        __vx27_copy([1.5, -0, 2]),
        __vx27_copy([{}, [], "s"]),
        __vx27_copy([1, "two", null, undefined, true, 2.5]),
        __vx27_copy(Object.freeze(["a", "b"])),
        __vx27_copy([]),
        __vx27_copy([1, 2, 3, 4, 5, 6, 7, 8]),
        __vx27_copy([1, 2, 3, 4, 5, 6, 7, 8, 9]),
        __vx27_copy(holey),
        __vx27_copy(sparse),
        __vx27_copy(deleted),
        __vx27_copy(new Proxy([1, 2], {})),
        __vx27_copy("abc"),
        __vx27_copy({ length: 2, 0: 1, 1: 2 }),
    ];
    const ascii = "plain <ascii> & 'text'";
    const multi = "café \u{1F680} ünï";
    const lone = "\u{1F680}".slice(0, 1);
    const cut = "a\u{1F680}b".slice(0, 2);
    const rope = ascii + multi + String(Math.random() > 2);
    const echoes = [
        __vx27_echo(ascii) === ascii,
        __vx27_echo(multi) === multi,
        __vx27_echo(lone) === "�",
        __vx27_echo(cut) === "a�",
        __vx27_echo(rope) === rope,
    ];
    const views = [__vx27_view(lone), __vx27_view(cut), __vx27_view(__vx27_box(1)), __vx27_view(__vx27_box(6))];
    const boxes = [
        __vx27_box(0) === "abc",
        __vx27_box(1) === "é\u{1F680}",
        __vx27_box(6) === "x".repeat(40),
        __vx27_box(7) === "x".repeat(40) + "é",
    ];
    const throws = [2, 3, 4, 5].map((k) => {
        try {
            __vx27_box(k);
            return 0;
        } catch (e) {
            return e instanceof TypeError ? 1 : 2;
        }
    });
    const got = JSON.stringify([copies, echoes, views, boxes, throws]);
    got === "[[3,3,3,6,2,0,8,-1,-1,-1,-1,-1,-1,-1],[true,true,true,true,true],[2,2,1,1],[true,true,true,true],[1,1,1,1]]" ? 1 : got;
"""

// `__vx27_copy(v)`: the element count `NativePackedArrayCopyInEnv` copied, -1 when it refused `v`, -2 when a copied
// word differs from the per-element read.
HostVx27Copy(env: mut NativeEnv, fp: u64): word.Value {
    arr := CapiFrameArg(&*env, fp, 0)
    var buf: [Vx27CopyCap]word.Value = [0; Vx27CopyCap]
    n := NativePackedArrayCopyInEnv(env, arr, mut buf[..]) else {
        return word.BoxInt32(Vx27Refused)
    }
    for i in 0..n {
        at := NativePackedArrayAtInEnv(env, arr, i) else {
            return word.BoxInt32(Vx27Mismatch)
        }
        if at != buf[Cast[int](i)] {
            return word.BoxInt32(Vx27Mismatch)
        }
    }
    return word.BoxInt32(Cast[i32](n))
}

// `__vx27_view(s)`: 1 when the UTF-8 view of `s` is borrowed, 2 when copied, -1 for a non-string.
HostVx27View(env: mut NativeEnv, fp: u64): word.Value {
    var sc := env.scratch.Sub() else {
        return CapiThrowRangeError(env, "vx27: scratch out of memory")
    }
    defer sc.Free()
    got := NativeStringViewBytesInEnv(&*env, CapiFrameArg(&*env, fp, 0), &sc) else {
        return CapiThrowRangeError(env, "vx27: scratch out of memory")
    }
    sv := got else {
        return word.BoxInt32(Vx27Refused)
    }
    match sv {
        .Borrowed(bytes) {
            _ = bytes
            return word.BoxInt32(Vx27ViewBorrowed)
        }
        .Copied(bytes) {
            _ = bytes
            return word.BoxInt32(Vx27ViewCopied)
        }
    }
}

// `__vx27_echo(s)`: a new string boxed from the UTF-8 view of `s`, copied out of the heap first (a borrowed view
// lasts only until the next allocation).
HostVx27Echo(env: mut NativeEnv, fp: u64): word.Value {
    var sc := env.scratch.Sub() else {
        return CapiThrowRangeError(env, "vx27: scratch out of memory")
    }
    defer sc.Free()
    got := NativeStringViewBytesInEnv(&*env, CapiFrameArg(&*env, fp, 0), &sc) else {
        return CapiThrowRangeError(env, "vx27: scratch out of memory")
    }
    sv := got else {
        return word.BoxInt32(Vx27Refused)
    }
    bytes_in := match sv {
        .Borrowed(bytes) { bytes }
        .Copied(bytes) { bytes }
    }
    own := sc.Slice[u8](bytes_in.Len()) else {
        return CapiThrowRangeError(env, "vx27: scratch out of memory")
    }
    own.CopyFrom(bytes_in)
    return NativeBoxUtf8BytesInEnv(env, own[..])
}

// `__vx27_box(k)`: the string `NativeBoxUtf8BytesInEnv` makes of byte case `k`.
HostVx27Box(env: mut NativeEnv, fp: u64): word.Value {
    k := CapiFrameArg(&*env, fp, 0)
    if !word.IsInt32(k) {
        return word.BoxInt32(Vx27Refused)
    }
    return match word.UnboxInt32(k) {
        Vx27BoxAscii { NativeBoxUtf8BytesInEnv(env, Vx27AsciiBytes) }
        Vx27BoxUtf8 { NativeBoxUtf8BytesInEnv(env, Vx27Utf8Bytes) }
        Vx27BoxBadLead { NativeBoxUtf8BytesInEnv(env, Vx27BadLeadBytes) }
        Vx27BoxSurrogate { NativeBoxUtf8BytesInEnv(env, Vx27SurrogateBytes) }
        Vx27BoxOverlong { NativeBoxUtf8BytesInEnv(env, Vx27OverlongBytes) }
        Vx27BoxTruncated { NativeBoxUtf8BytesInEnv(env, Vx27TruncatedBytes) }
        Vx27BoxLongAscii { HostVx27BoxLong(env, false) }
        Vx27BoxLongTail { HostVx27BoxLong(env, true) }
        _ { word.BoxInt32(Vx27Refused) }
    }
}

// Boxes forty 'x' bytes, followed by a two-byte "é" when `tail`.
HostVx27BoxLong(env: mut NativeEnv, tail: bool): word.Value {
    var sc := env.scratch.Sub() else {
        return CapiThrowRangeError(env, "vx27: scratch out of memory")
    }
    defer sc.Free()
    n := Vx27LongRun + (if tail { Vx27TailBytes.Len() } else { 0 })
    b := sc.Slice[u8](n) else {
        return CapiThrowRangeError(env, "vx27: scratch out of memory")
    }
    for i in 0..Vx27LongRun {
        b[i] = Vx27LongByte
    }
    if tail {
        (mut b[Vx27LongRun..n]).CopyFrom(Vx27TailBytes)
    }
    return NativeBoxUtf8BytesInEnv(env, b[..])
}

struct Vx27State {
    installed: bool
    result: i32
}

struct Vx27Run {
    a: &Arena
    st: Vx27State
}

Vx27Install(w: mut Inside): bool {
    copy := MakeSyncHostFnDesc("copy", 1, false, false, false, false)
    w.DefineHostFunction("__vx27_copy", MakeSyncHostFnBindingRaw(copy, HostVx27Copy)) else { return false }
    view_desc := MakeSyncHostFnDesc("view", 1, false, false, false, false)
    w.DefineHostFunction("__vx27_view", MakeSyncHostFnBindingRaw(view_desc, HostVx27View)) else { return false }
    echo := MakeSyncHostFnDesc("echo", 1, true, true, false, false)
    w.DefineHostFunction("__vx27_echo", MakeSyncHostFnBindingRaw(echo, HostVx27Echo)) else { return false }
    box := MakeSyncHostFnDesc("box", 1, true, true, false, false)
    w.DefineHostFunction("__vx27_box", MakeSyncHostFnBindingRaw(box, HostVx27Box)) else { return false }
    return true
}

Vx27Body(w: mut Inside, st: mut Vx27State) {
    st.installed = Vx27Install(w)
    if !st.installed {
        return
    }
    v := w.Eval("vx27.js", Vx27Js) else { return }
    if word.IsInt32(v) {
        st.result = word.UnboxInt32(v)
    }
}

Vx27RunBody(e: mut Engine, sc: &Scope, r: mut Vx27Run) {
    _ = sc
    var c := e.NewCluster(r.a, ClusterOptions.Default()) else { return }
    leak := c.Enter(&*e, r.a, none, mut r.st, Vx27Body) else {
        c.Close(e)
        return
    }
    _ = leak
    c.Close(e)
}

test "native-env bulk packed-array copy, exact UTF-8 views and validated UTF-8 boxing" (sys: &System) {
    var r := Vx27Run(a: sys.arena, st: Vx27State(installed: false, result: 0))
    RunWithHeap[mut Vx27Run](sys.arena, sys.heap, sys.io, Options.Default(), mut r, Vx27RunBody) else {
        Assert(false)
        return
    }
    Assert(r.st.installed)
    Assert(r.st.result == 1)
}
