// regression: the env-level primitives a synchronous host function needs to build branded native instances
// with no caller arena (`api/native_env_objects.mk`): `RegisterNativeClassesInto`, `PrepareNativeAlloc` plans carried
// in per-agent embedder words, `NativeAllocInstanceInEnv` / member read-write / brand checks, packed-array reads that
// accept frozen arrays and refuse everything else, and `NativeArgsArrayInEnv` with the ENTRY-time argument count:
// temporaries reserved on a native top frame extend that frame's argc cell, so a count read after `ReserveTop` used to
// gather the temporaries as extra arguments.

import oct_heap.word

// The test class: one member, holding the gathered arguments array.
const Vx19ClassName: str = "__vx19_box"
const Vx19MemberCount: u32 = 1
const Vx19ArgsSlot: u32 = 0
const Vx19NoBrandSlots: []BrandSlotDesc = []

// Embedder words carrying the allocation plan: class id and shape id, then cell size, then the shape's inline
// capacity (at least the member count; the shape decides it).
const Vx19EmbedIds: u32 = 0
const Vx19EmbedCell: u32 = 1
const Vx19EmbedInlineCap: u32 = 2
const Vx19Shift32: u64 = 32
const Vx19Mask32: u64 = 0xFFFF_FFFF

// Temporaries the boxing host function reserves before gathering its arguments.
const Vx19TempCount: u64 = 2
const Vx19TempArgs: u64 = 0
const Vx19TempInst: u64 = 1

// What the reading host functions return for a value they refuse.
const Vx19Refused: i32 = -1

const Vx19Js: str = """
    const h = __vx19_box(10, 20, 30);
    const counts = [__vx19_count(h), __vx19_count(__vx19_box()), __vx19_count(__vx19_box("a"))];
    const forged = [__vx19_count({}), __vx19_count([1, 2, 3]), __vx19_count(Object.create(Object.getPrototypeOf(h)))];
    const sparse = [1, 2, 3];
    sparse[100000] = 4;
    const lens = [
        __vx19_len([1, 2, 3, 4]),
        __vx19_len(Object.freeze([5, 6])),
        __vx19_len(new Proxy([1, 2], {})),
        __vx19_len(sparse),
        __vx19_len("abc"),
        __vx19_len(new Int8Array(3)),
    ];
    const got = JSON.stringify([counts, forged, lens]);
    got === "[[3,0,1],[-1,-1,-1],[4,2,-1,-1,-1,-1]]" ? 1 : got;
"""

Vx19Plan(env: &NativeEnv): NativeAllocPlan {
    ids := NativeEmbedderSlotInEnv(env, Vx19EmbedIds)
    return NativeAllocPlan(
        class_id: Trunc[u32](ids & Vx19Mask32),
        shape_id: Trunc[u32](ids >> Vx19Shift32),
        cell_size: NativeEmbedderSlotInEnv(env, Vx19EmbedCell),
        member_count: Vx19MemberCount,
        inline_cap: Trunc[u32](NativeEmbedderSlotInEnv(env, Vx19EmbedInlineCap)),
    )
}

// `__vx19_box(...args)`: a branded instance holding its arguments as a packed array.
HostVx19Box(env: mut NativeEnv, fp: u64): word.Value {
    argc := CapiFrameArgCount(&*env, fp)
    plan := Vx19Plan(&*env)
    t := BlockingReserveTop(env, Vx19TempCount) else {
        return CapiThrowRangeError(env, "vx19: out of memory")
    }
    defer BlockingRelease(env, t)
    args := NativeArgsArrayInEnv(env, fp, 0, argc)
    if !word.IsObject(args) {
        return args
    }
    NativeTempStore(env, &t, Vx19TempArgs, args)
    inst := NativeAllocInstanceInEnv(env, &plan, 0) else {
        return CapiThrowRangeError(env, "vx19: allocation failed")
    }
    NativeTempStore(env, &t, Vx19TempInst, inst)
    h := NativeTempLoad(&*env, &t, Vx19TempInst)
    if !NativeWriteMemberInEnv(env, h, Vx19ArgsSlot, NativeTempLoad(&*env, &t, Vx19TempArgs)) {
        return CapiThrowRangeError(env, "vx19: member write failed")
    }
    return NativeTempLoad(&*env, &t, Vx19TempInst)
}

// `__vx19_count(h)`: the number of arguments a genuine box holds, or -1 for anything else.
HostVx19Count(env: mut NativeEnv, fp: u64): word.Value {
    h := CapiFrameArg(&*env, fp, 0)
    plan := Vx19Plan(&*env)
    if NativeInstanceHandleInEnv(&*env, h, plan.class_id).IsNone() {
        return word.BoxInt32(Vx19Refused)
    }
    n := NativePackedArrayLenInEnv(env, NativeReadMemberInEnv(&*env, h, Vx19ArgsSlot)) else {
        return word.BoxInt32(Vx19Refused)
    }
    return word.BoxInt32(Cast[i32](n))
}

// `__vx19_len(v)`: the length of a packed (possibly frozen) array, or -1 for anything else.
HostVx19Len(env: mut NativeEnv, fp: u64): word.Value {
    n := NativePackedArrayLenInEnv(env, CapiFrameArg(&*env, fp, 0)) else {
        return word.BoxInt32(Vx19Refused)
    }
    return word.BoxInt32(Cast[i32](n))
}

struct Vx19State {
    installed: bool
    result: i32
}

struct Vx19Run {
    a: &Arena
    st: Vx19State
}

Vx19Install(w: mut Inside): bool {
    var descs: [1]NativeClassDesc = [NativeClassDesc(
        name: Vx19ClassName,
        parent_name: "",
        member_count: Vx19MemberCount,
        weak_slot_mask: 0,
        has_external: false,
        brand_slots: Vx19NoBrandSlots,
        methods: EmptyNativeClassMethods,
        ctor: none,
        trace: none,
    )]
    var ids: [1]u32 = [0]
    w.RegisterNativeClassesInto(&descs, mut ids) else { return false }
    plan := w.PrepareNativeAlloc(ids[0]) else { return false }
    if plan.member_count != Vx19MemberCount || plan.inline_cap < Vx19MemberCount {
        return false
    }
    if !w.SetEmbedderSlot(Vx19EmbedIds, u64(plan.class_id) | (u64(plan.shape_id) << Vx19Shift32)) ||
        !w.SetEmbedderSlot(Vx19EmbedCell, plan.cell_size) || w.EmbedderSlot(Vx19EmbedCell) != plan.cell_size ||
        !w.SetEmbedderSlot(Vx19EmbedInlineCap, u64(plan.inline_cap)) {
        return false
    }
    box := MakeSyncHostFnDesc("box", 0, true, true, false, false)
    w.DefineHostFunction("__vx19_box", MakeSyncHostFnBindingRaw(box, HostVx19Box)) else { return false }
    count := MakeSyncHostFnDesc("count", 1, false, false, false, false)
    w.DefineHostFunction("__vx19_count", MakeSyncHostFnBindingRaw(count, HostVx19Count)) else { return false }
    len := MakeSyncHostFnDesc("len", 1, false, false, false, false)
    w.DefineHostFunction("__vx19_len", MakeSyncHostFnBindingRaw(len, HostVx19Len)) else { return false }
    return true
}

Vx19Body(w: mut Inside, st: mut Vx19State) {
    st.installed = Vx19Install(w)
    if !st.installed {
        return
    }
    v := w.Eval("vx19.js", Vx19Js) else { return }
    if word.IsInt32(v) {
        st.result = word.UnboxInt32(v)
    }
}

Vx19RunBody(e: mut Engine, sc: &Scope, r: mut Vx19Run) {
    _ = sc
    var c := e.NewCluster(r.a, ClusterOptions.Default()) else { return }
    leak := c.Enter(&*e, r.a, none, mut r.st, Vx19Body) else {
        c.Close(e)
        return
    }
    _ = leak
    c.Close(e)
}

test "native-env instances, brands, packed arrays and entry-argc argument gathering" (sys: &System) {
    var r := Vx19Run(a: sys.arena, st: Vx19State(installed: false, result: 0))
    RunWithHeap[mut Vx19Run](sys.arena, sys.heap, sys.io, Options.Default(), mut r, Vx19RunBody) else {
        Assert(false)
        return
    }
    Assert(r.st.installed)
    Assert(r.st.result == 1)
}
