// Builtin call intrinsics of the Helios O2 lowering: a `Call` / `CallUndefThis` site whose call feedback
// names exactly one target that is a builtin native below (the live tier hydrates such a site's profile, as it does
// a bound host function's) lowers without the generic native frame:
//   - `Math.floor(x)` inline: `CheckFunction(callee, %Math.floor%)`, then a Number `x` takes `Float64Floor` and boxes
//     an Int32 when the floor is one (never `-0`, which `Float64IsInt32` excludes), else a Double; any other `x`
//     takes the generic `CallJs`, which runs `ToNumber` and may run script.
//   - `Math.imul` on two Int32 operands and `Number.isNaN` on a Number
//     lower to pure arithmetic. Guard failures resume at the original call.
//   - `Array.prototype.push(v)`: a direct 3-argument shim call (`LowHostBuiltinDirect`,
//     `HeliosClusterBuiltinDirect(cx, callee, this, arg0)`, like `W3B`'s RegExp leaf) that runs the builtin's fast
//     path with no `VmStack` native frame, no `EnterNative` and no `AdapterCallNative`, after checking the callee is
//     that builtin; any other callee, receiver or argument takes the full `runtime.Call` inside the same leaf. The
//     site is a full safepoint (collect, throw, run script), so no speculation and no deoptimization is needed.
//   - `String(v)` (I4): `CheckFunction(callee, %String%)`, then an Int32 `v` takes the dedicated `String(int32)` leaf
//     (`LowHostInt32String`, `HeliosClusterInt32String`), which formats from compile-time tables and runs no script,
//     and any other `v` the direct builtin shim above; a site whose Function check already failed keeps the shim alone.
// A builtin is known by its function index: the cluster's native 0 (`LowSource.NativeBase`, `NativeTable.Index(0)`)
// plus its native ordinal (`table.NativeOrdinalOfMethod` / `NativeOrdinalOfIntrinsic`), the function the object
// `Install` made for it names, never by a property's current value.

import helios_ir
import layout
import oct_exec.builtins.table
import oct_front.lumen
import oct_object.realm

/// Synthetic host-fast entry id of the direct builtin leaf: outside the host-function table's index
/// range and clear of `LowHostProtoBit` and `LowHostCreateClosureBit`, so no bit test claims it before the equality
/// tests every dispatcher makes first. Owned by `helios_ir`, whose Mach lift recognises it below this layer.
export const LowHostBuiltinDirect: u32 = helios_ir.MachHostBuiltinDirect

/// Synthetic host-fast entry id of the direct `String(int32)` leaf, owned by `helios_ir` as
/// `LowHostBuiltinDirect` is: `(callee, this, arg0)` with `arg0` an Int32 and the callee already guarded to be
/// `%String%`, so the leaf only formats (it may collect and throw on out of memory, never runs script).
export const LowHostInt32String: u32 = helios_ir.MachHostInt32String

/// The builtins Helios lowers by name.
export enum LowBuiltin: u8 {
    /// No builtin this lowering knows.
    None
    /// `%Math.floor%`.
    MathFloor
    /// %Math.imul%.
    MathImul
    /// %Number.isNaN%.
    NumberIsNaN
    /// `%Array.prototype.push%`.
    ArrayPush
    /// The call method on Function.prototype.
    FunctionCall
    /// `%String%`.
    String
}

/// The builtins `LowBuiltin` names, each as a native ordinal (`LowBuiltinOrdinals`) or as a function index
/// (`LowResolveBuiltinOrds`), resolved once per compile.
export struct LowBuiltinOrds {
    /// True once resolved.
    export ready: bool
    /// `%Math.floor%`'s, or `LowNoOrdinal`.
    export floor: u32
    /// %Math.imul%, or LowNoOrdinal.
    export imul: u32
    /// %Number.isNaN%, or LowNoOrdinal.
    export is_nan: u32
    /// `%Array.prototype.push%`'s, or `LowNoOrdinal`.
    export push: u32
    /// Function.prototype.call, resolved from the installed builtin table.
    export call: u32
    /// `%String%`'s, or `LowNoOrdinal`.
    export string: u32
}

/// An ordinal or function index no builtin has (the tables are far smaller than 2^32 rows); also
/// `LowSource.NativeBase`'s answer when no native table is connected.
export const LowNoOrdinal: u32 = 0xFFFF_FFFF

/// The unresolved ordinals (`LowState`'s initial value).
export LowBuiltinOrdsUnresolved(): LowBuiltinOrds {
    return LowBuiltinOrds(ready: false, floor: LowNoOrdinal, imul: LowNoOrdinal, is_nan: LowNoOrdinal,
        push: LowNoOrdinal, call: LowNoOrdinal, string: LowNoOrdinal)
}

// Assign the same ordinals as the installer once at build time. The native
// base is still a property of the current cluster.
const InstalledBuiltinOrds: LowBuiltinOrds = BuildBuiltinOrds() fuel 4_000_000

/// Native ordinals for the builtins lowered by Helios.
export LowBuiltinOrdinals(): LowBuiltinOrds {
    return InstalledBuiltinOrds
}

BuildBuiltinOrds(): LowBuiltinOrds {
    return LowBuiltinOrds(
        ready: true,
        floor: LowOrdinalOr(table.NativeOrdinalOfMethod(realm.IntrinsicId.Math, "floor")),
        imul: LowOrdinalOr(table.NativeOrdinalOfMethod(realm.IntrinsicId.Math, "imul")),
        is_nan: LowOrdinalOr(table.NativeOrdinalOfMethod(realm.IntrinsicId.Number, "isNaN")),
        push: LowOrdinalOr(table.NativeOrdinalOfMethod(realm.IntrinsicId.ArrayProto, "push")),
        call: LowOrdinalOr(table.NativeOrdinalOfMethod(realm.IntrinsicId.FunctionProto, "call")),
        string: LowOrdinalOr(table.NativeOrdinalOfIntrinsic(realm.IntrinsicId.String)),
    )
}

/// The builtins' function indexes in a cluster whose native 0 is function `native_base` (`NativeTable.Index(0)`):
/// none of them when `native_base` is `LowNoOrdinal` (no native table connected).
export LowResolveBuiltinOrds(native_base: u32): LowBuiltinOrds {
    ords := LowBuiltinOrdinals()
    return LowBuiltinOrds(
        ready: true,
        floor: LowFnIndexOf(native_base, ords.floor),
        imul: LowFnIndexOf(native_base, ords.imul),
        is_nan: LowFnIndexOf(native_base, ords.is_nan),
        push: LowFnIndexOf(native_base, ords.push),
        call: LowFnIndexOf(native_base, ords.call),
        string: LowFnIndexOf(native_base, ords.string),
    )
}

// The function index of native `ordinal` under `native_base`, or `LowNoOrdinal` when either is unknown.
LowFnIndexOf(native_base: u32, ordinal: u32): u32 {
    if native_base == LowNoOrdinal || ordinal == LowNoOrdinal || ordinal > LowNoOrdinal -% 1 -% native_base {
        return LowNoOrdinal
    }
    return native_base +% ordinal
}

// `o`'s ordinal, or `LowNoOrdinal` for none.
LowOrdinalOr(o: ?u32): u32 {
    if v := o {
        return v
    }
    return LowNoOrdinal
}

/// The builtin `target` names under `ords` (both native ordinals or both function indexes), or `LowBuiltin.None`.
export LowBuiltinOf(ords: &LowBuiltinOrds, target: u32): LowBuiltin {
    if target == LowNoOrdinal {
        return LowBuiltin.None
    }
    if target == ords.floor {
        return LowBuiltin.MathFloor
    }
    if target == ords.imul { return LowBuiltin.MathImul }
    if target == ords.is_nan { return LowBuiltin.NumberIsNaN }
    if target == ords.call { return LowBuiltin.FunctionCall }
    if target == ords.push {
        return LowBuiltin.ArrayPush
    }
    if target == ords.string {
        return LowBuiltin.String
    }
    return LowBuiltin.None
}

// Lowers a builtin named by the site's single-target profile. False leaves the call to the rest
// of `LowEmitCallOp`. `has_this` distinguishes `Call` (a method call) from `CallUndefThis`.
LowEmitBuiltinCall[V: ValidityCells](
    st: mut LowState,
    b: mut Builder,
    g: mut helios_ir.Graph,
    cells: &V,
    native_base: u32,
    prof: &SiteProfile,
    callee: helios_ir.NodeId,
    this_n: helios_ir.NodeId,
    run: &lumen.Operand,
    dest: u32,
    has_this: bool,
): layout.CompileError!bool {
    if prof.ntargets != 1 {
        return false
    }
    if !st.builtins.ready {
        st.builtins = LowResolveBuiltinOrds(native_base)
    }
    target := prof.targets[0]
    kind := LowBuiltinOf(&st.builtins, target)
    if kind == LowBuiltin.FunctionCall && has_this && run.count > 0 {
        if b.SiteHolds(helios_ir.CheckKind.Function) || b.SiteHolds(helios_ir.CheckKind.SameRealm) {
            return false
        }
        // The target and its receiver are already in order. Guard the
        // builtin, then let the ordinary call handle the target, including
        // proxies, bound functions and the non-callable TypeError case.
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, callee, u64(target))
        // A builtin installed during bootstrap can have an implicit primary owner.
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.SameRealm, helios_ir.Op.CheckSameRealm, callee, 1)
        st.args.Clear()
        st.args.Push(this_n) else { fail LowOom() }
        for i in int(run.val)..int(run.val) + int(run.count) {
            st.args.Push(try b.Reg(i)) else { fail LowOom() }
        }
        flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
        result := try b.Call(g, helios_ir.Op.CallJs, 0, st.args.Items(), flags, dest)
        try b.SetReg(int(dest), result)
        return true
    }
    if kind == LowBuiltin.None || kind == LowBuiltin.FunctionCall ||
        (run.count != 1 && run.count != 2) || (run.count == 2) != (kind == LowBuiltin.MathImul) {
        return false
    }
    arg0 := try b.Reg(int(run.val))
    return match kind {
        .MathImul {
            arg1 := try b.Reg(int(run.val) + 1)
            try LowEmitImul(b, g, cells, callee, arg0, arg1, dest, target)
        }
        .NumberIsNaN {
            try LowEmitIsNaN(b, g, cells, callee, arg0, dest, target)
        }
        .MathFloor {
            if !has_this || b.SiteHolds(helios_ir.CheckKind.Function) {
                false
            } else {
                try LowEmitMathFloorCall(st, b, g, cells, callee, this_n, arg0, dest, target)
            }
        }
        .ArrayPush {
            if !has_this { false } else { try LowEmitDirectShimCall(st, b, g, u64(LowHostBuiltinDirect), callee, this_n, arg0, dest) }
        }
        .String {
            if b.SiteHolds(helios_ir.CheckKind.Function) {
                try LowEmitDirectShimCall(st, b, g, u64(LowHostBuiltinDirect), callee, this_n, arg0, dest)
            } else {
                try LowEmitStringCall(st, b, g, cells, callee, this_n, arg0, dest, target)
            }
        }
        .None | .FunctionCall { false }
    }
}

// ECMA-262 21.3.2.20 Math.imul (sec-math.imul)
// On Int32 inputs, ToUint32 preserves all bits. The low word is the
// signed result, including zero. Neither overflow nor -0 needs an exit.
LowEmitImul[V: ValidityCells](
    b: mut Builder, g: mut helios_ir.Graph, cells: &V, callee: helios_ir.NodeId,
    left: helios_ir.NodeId, right: helios_ir.NodeId, dest: u32, target: u32,
): layout.CompileError!bool {
    if b.SiteHolds(helios_ir.CheckKind.Function) || b.SiteHolds(helios_ir.CheckKind.Int32) { return false }
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, callee, u64(target))
    tag := u64(u8(helios_ir.TagKind.Int32))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, left, tag)
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, right, tag)
    blk := b.Block()
    x := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[left])
    y := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[right])
    product := try g.Add(blk, helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, &[x, y])
    result := try g.Add(blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, &[product])
    try b.SetReg(int(dest), result)
    return true
}

// ECMA-262 21.1.2.4 Number.isNaN (sec-number.isnan)
// This predicate never coerces its argument. Non-numeric arguments go
// to the original call, which also handles a replaced method.
LowEmitIsNaN[V: ValidityCells](
    b: mut Builder, g: mut helios_ir.Graph, cells: &V, callee: helios_ir.NodeId,
    arg: helios_ir.NodeId, dest: u32, target: u32,
): layout.CompileError!bool {
    if b.SiteHolds(helios_ir.CheckKind.Function) || b.SiteHolds(helios_ir.CheckKind.Number) { return false }
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, callee, u64(target))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Number, helios_ir.Op.CheckTag, arg, u64(u8(helios_ir.TagKind.Number)))
    blk := b.Block()
    x := try g.Add(blk, helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, &[arg])
    test_nan := try g.Add(blk, helios_ir.Op.Float64IsNaN, helios_ir.Rep.Bit, &[x])
    result := try g.Add(blk, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, &[test_nan])
    try b.SetReg(int(dest), result)
    return true
}

// ECMA-262 22.1.1.1 String ( value ) (sec-string-constructor-string-value), called (no NewTarget) with one argument:
// step 2's ToString(value), returned as is (step 4). The callee is guarded to be `%String%` (function index
// `fn_index`), as `Math.floor`'s is: a replaced `String` deoptimizes once, and the site's held Function check then
// keeps the generic direct shim. An Int32 `value` takes the `String(int32)` leaf (`LowHostInt32String`: the agent's
// cached atom for 0..1023, else the digits from the compile-time tables in one flat string, I4), which may
// collect and throw on out of memory but runs no script; any other `value` takes the direct builtin shim, which checks
// the callee again and runs `ToString` or the full call.
LowEmitStringCall[V: ValidityCells](
    st: mut LowState,
    b: mut Builder,
    g: mut helios_ir.Graph,
    cells: &V,
    callee: helios_ir.NodeId,
    this_n: helios_ir.NodeId,
    v: helios_ir.NodeId,
    dest: u32,
    fn_index: u32,
): layout.CompileError!bool {
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, callee, u64(fn_index))
    blk := b.Block()
    is_str := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.String)), &[v])
    str_blk := try g.AddBlock()
    non_str_blk := try g.AddBlock()
    _ = try g.SetBranch(blk, is_str, str_blk, non_str_blk)

    is_i32 := try g.AddImm(non_str_blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), &[v])
    i32_blk := try g.AddBlock()
    other_blk := try g.AddBlock()
    _ = try g.SetBranch(non_str_blk, is_i32, i32_blk, other_blk)

    st.preds.Clear()
    st.dest = dest

    b.SetBlock(str_blk)
    try LowAddPred(st, str_blk, v)

    b.SetBlock(i32_blk)
    st.args.Clear()
    st.args.Push(callee) else { fail LowOom() }
    st.args.Push(this_n) else { fail LowOom() }
    st.args.Push(v) else { fail LowOom() }
    i32_flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow
    i32_res := try b.Call(g, helios_ir.Op.CallFast, LowHostEntryBit | u64(LowHostInt32String), st.args.Items(), i32_flags, dest)
    try LowAddPred(st, b.Block(), i32_res)

    b.SetBlock(other_blk)
    st.args.Clear()
    st.args.Push(callee) else { fail LowOom() }
    st.args.Push(this_n) else { fail LowOom() }
    st.args.Push(v) else { fail LowOom() }
    flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
    other_res := try b.Call(g, helios_ir.Op.CallFast, LowHostEntryBit | u64(LowHostBuiltinDirect), st.args.Items(), flags, dest)
    try LowAddPred(st, b.Block(), other_res)

    try LowJoin(st, b, g)
    return true
}

/// Staged C-ABI call for a two-argument method loaded from Map.prototype.
export const LowHostStagedSet: u32 = helios_ir.MachHostStagedSet

// The upper payload of the host-call immediate carries an optional
// expected native function index. Machine code must guard it on every call.
const MapSetOrd: u32 = LowOrdinalOr(table.NativeOrdinalOfMethod(realm.IntrinsicId.MapProto, "set")) fuel 2_000_000
const SetAddOrd: u32 = LowOrdinalOr(table.NativeOrdinalOfMethod(realm.IntrinsicId.SetProto, "add")) fuel 2_000_000

const MapGetOrd: u32 = LowOrdinalOr(table.NativeOrdinalOfMethod(realm.IntrinsicId.MapProto, "get")) fuel 2_000_000
const MapHasOrd: u32 = LowOrdinalOr(table.NativeOrdinalOfMethod(realm.IntrinsicId.MapProto, "has")) fuel 2_000_000
const SetHasOrd: u32 = LowOrdinalOr(table.NativeOrdinalOfMethod(realm.IntrinsicId.SetProto, "has")) fuel 2_000_000
const WeakMapHasOrd: u32 = LowOrdinalOr(table.NativeOrdinalOfMethod(realm.IntrinsicId.WeakMapProto, "has")) fuel 2_000_000
const WeakSetHasOrd: u32 = LowOrdinalOr(table.NativeOrdinalOfMethod(realm.IntrinsicId.WeakSetProto, "has")) fuel 2_000_000

/// Two-argument Map.set or single-argument Set.add.
export const HintWrite: u32 = 0
/// Map.prototype.has.
export const HintMapHas: u32 = 1
/// Map.prototype.get.
export const HintMapGet: u32 = 2
/// Set.prototype.has.
export const HintSetHas: u32 = 3
/// WeakMap.prototype.has.
export const HintWeakMap: u32 = 4
/// WeakSet.prototype.has.
export const HintWeakSet: u32 = 5

LowIndexHint(base: u32, ordinal: u32, kind: u32): u64 {
    target := LowFnIndexOf(base, ordinal)
    if target == LowNoOrdinal || target == 0 || target > layout.DescriptorIndexMask { return 0 }
    return u64(target | (kind << layout.DescriptorKindShift)) << 32
}

LowSingleHint(base: u32, source: MethodSource, prof: &SiteProfile): u64 {
    target := if prof.ntargets == 1 { prof.targets[0] } else { LowNoOrdinal }
    if source == MethodSource.Map || source == MethodSource.MapGet {
        if target == LowFnIndexOf(base, MapGetOrd) || source == MethodSource.MapGet { return LowIndexHint(base, MapGetOrd, HintMapGet) }
        return LowIndexHint(base, MapHasOrd, HintMapHas)
    }
    if source == MethodSource.Set || source == MethodSource.SetHas {
        if target == LowFnIndexOf(base, SetHasOrd) || source == MethodSource.SetHas { return LowIndexHint(base, SetHasOrd, HintSetHas) }
        return LowIndexHint(base, SetAddOrd, HintWrite)
    }
    if source == MethodSource.WeakMap { return LowIndexHint(base, WeakMapHasOrd, HintWeakMap) }
    if source == MethodSource.WeakSet { return LowIndexHint(base, WeakSetHasOrd, HintWeakSet) }
    return 0
}

LowEmitStagedSet(
    base: u32, st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, callee: helios_ir.NodeId,
    receiver: helios_ir.NodeId, key: helios_ir.NodeId, val: helios_ir.NodeId, dest: u32,
): layout.CompileError!bool {
    st.args.Clear()
    st.args.Push(callee) else { fail LowOom() }
    st.args.Push(receiver) else { fail LowOom() }
    st.args.Push(key) else { fail LowOom() }
    st.args.Push(val) else { fail LowOom() }
    flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
    c := try b.Call(g, helios_ir.Op.CallFast, LowHostEntryBit | LowIndexHint(base, MapSetOrd, HintWrite) | u64(LowHostStagedSet), st.args.Items(), flags, dest)
    try b.SetReg(int(dest), c)
    return true
}

// A direct 3-argument shim call `CallFast(LowHostEntryBit | entry)` on `(callee, this, arg0)`, a full safepoint whose
// leaf checks the callee itself and falls back to `runtime.Call`: `LowHostBuiltinDirect` or
// `LowHostRegExpDirect` (`W2C`).
LowEmitDirectShimCall(
    st: mut LowState,
    b: mut Builder,
    g: mut helios_ir.Graph,
    entry: u64,
    callee: helios_ir.NodeId,
    this_n: helios_ir.NodeId,
    arg0: helios_ir.NodeId,
    dest: u32,
): layout.CompileError!bool {
    st.args.Clear()
    st.args.Push(callee) else { fail LowOom() }
    st.args.Push(this_n) else { fail LowOom() }
    st.args.Push(arg0) else { fail LowOom() }
    flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
    c := try b.Call(g, helios_ir.Op.CallFast, LowHostEntryBit | u64(entry), st.args.Items(), flags, dest)
    try b.SetReg(int(dest), c)
    return true
}

// ECMA-262 21.3.2.16 Math.floor (sec-math.floor) on a Number: the floor of `x` as an Int32 word when it is an int32
// other than `-0` (Float64IsInt32), else as a Double word (`-0`, NaN, the infinities and integers past int32 stay
// doubles, as `Number::floor` gives them); a non-Number takes the generic call (ToNumber may run script). The callee
// is guarded to be `%Math.floor%` (function index `fn_index`): a replaced `Math.floor` deoptimizes once, and the
// site's held Function check then keeps it generic.
LowEmitMathFloorCall[V: ValidityCells](
    st: mut LowState,
    b: mut Builder,
    g: mut helios_ir.Graph,
    cells: &V,
    callee: helios_ir.NodeId,
    this_n: helios_ir.NodeId,
    x: helios_ir.NodeId,
    dest: u32,
    fn_index: u32,
): layout.CompileError!bool {
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, callee, u64(fn_index))
    blk := b.Block()
    is_num := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Number)), &[x])
    num_blk := try g.AddBlock()
    slow_blk := try g.AddBlock()
    _ = try g.SetBranch(blk, is_num, num_blk, slow_blk)

    st.preds.Clear()
    st.dest = dest

    f := try g.Add(num_blk, helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, &[x])
    fl := try g.Add(num_blk, helios_ir.Op.Float64Floor, helios_ir.Rep.Float64, &[f])
    is_i32 := try g.Add(num_blk, helios_ir.Op.Float64IsInt32, helios_ir.Rep.Bit, &[fl])
    i32_blk := try g.AddBlock()
    dbl_blk := try g.AddBlock()
    _ = try g.SetBranch(num_blk, is_i32, i32_blk, dbl_blk)

    fl_i := try g.Add(i32_blk, helios_ir.Op.TruncateFloat64ToInt32, helios_ir.Rep.Int32, &[fl])
    boxed_i := try g.Add(i32_blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, &[fl_i])
    try LowAddPred(st, i32_blk, boxed_i)

    boxed_d := try g.Add(dbl_blk, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, &[fl])
    try LowAddPred(st, dbl_blk, boxed_d)

    b.SetBlock(slow_blk)
    st.args.Clear()
    st.args.Push(callee) else { fail LowOom() }
    st.args.Push(this_n) else { fail LowOom() }
    st.args.Push(x) else { fail LowOom() }
    flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
    slow_res := try b.Call(g, helios_ir.Op.CallJs, 0, st.args.Items(), flags, dest)
    try LowAddPred(st, b.Block(), slow_res)

    try LowJoin(st, b, g)
    return true
}
