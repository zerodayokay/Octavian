// Why: Verify compile-time and helper invariants of the intrinsic installer generator.
// What: Three `test` blocks covering `InstanceType`/`Prefix`/`LaysOut`, `InitialWord` defaults, `PlanFits`, `RowOf`, `WellKnownDisplayName`, and `SamePropKey`.
// How: Exercises `gens` helpers directly against `builtins.table` and a populated `trusted.InstanceTypeTable`.

import builtins.table
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.shape
import oct_object.symbol

test "L1-70 gens: an intrinsic's instance type follows its row, and every row's type is one the installer lays out" {
    Assert(Layer() >= 3)
    Assert(InstanceType(table.Form.Object(instance_type: cell.InstanceArray)) == cell.InstanceArray)
    // A constructor's type has [[Construct]], a plain function's only [[Call]] (shape.RootFlags); a function has its
    // `length` and `name` before its rows, another object nothing.
    ctor := table.Form.Function(name: "Object", length: 1, call: table.ThrowTypeErrorNative, constructor: true)
    Assert(InstanceType(ctor) == cell.InstanceFunction && Prefix(ctor) == 2)
    Assert(InstanceType(table.Form.Function(name: "parseInt", length: 2, call: table.ThrowTypeErrorNative, constructor: false)) == cell.InstanceMethodFunction)
    Assert(Prefix(table.Form.Object(instance_type: cell.InstanceOrdinary)) == 0)
    // MethodCall names the native of a method row only; PropNativeCount counts methods and accessor getters/setters.
    Assert(MethodCall(table.PropValue.Method(call: table.ThrowTypeErrorNative, length: 0, polls: false)).IsSome())
    Assert(MethodCall(table.PropValue.Undefined).IsNone() && MethodCall(table.PropValue.String(s: "x")).IsNone())
    Assert(PropNativeCount(table.PropValue.Accessor(get: some(table.ThrowTypeErrorNative), set: none)) == 1)
    Assert(PropNativeCount(table.PropValue.Accessor(get: some(table.ThrowTypeErrorNative), set: some(table.ThrowTypeErrorNative))) == 2)
    Assert(!LaysOut(cell.InstanceMap) && !LaysOut(cell.InstanceDate) && !LaysOut(cell.InstanceRegExp))
    for row in table.Intrinsics {
        Assert(LaysOut(InstanceType(row.form)))
    }
}

test "L1-70 gens: a fresh intrinsic's internal words are its type's, with the specification's initial values" {
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    empty := word.EncodeString(77).Must()
    // ECMA-262 23.1.3, 21.1.3, 20.3.3, 22.1.3: length +0, [[NumberData]] +0, [[BooleanData]] false, [[StringData]] "".
    arr := types.Get(cell.InstanceArray)
    num := types.Get(cell.InstanceNumberWrapper)
    bln := types.Get(cell.InstanceBooleanWrapper)
    st := types.Get(cell.InstanceStringWrapper)
    Assert(arr.fixed_internal_words == 1 && InitialWord(&arr, 0, empty) == word.BoxInt32(0))
    Assert(num.fixed_internal_words == 1 && InitialWord(&num, 0, empty) == word.BoxInt32(0))
    Assert(bln.fixed_internal_words == 1 && InitialWord(&bln, 0, empty) == word.False)
    Assert(st.fixed_internal_words == 1 && InitialWord(&st, 0, empty) == empty)
    // A function's function index and capture count are raw 0 (so it sizes with no captures), its home object
    // undefined.
    for t in [cell.InstanceFunction, cell.InstanceMethodFunction] {
        f := types.Get(t)
        Assert(f.fixed_internal_words == 3)
        Assert(InitialWord(&f, 0, empty) == 0 && InitialWord(&f, 1, empty) == 0 && InitialWord(&f, 2, empty) == word.Undefined)
    }
    Assert(types.Get(cell.InstanceOrdinary).fixed_internal_words == 0)
}

test "L1-70 gens: a plan that is not the table's fails PlanFits" {
    n := table.Intrinsics.Len()
    total := Trunc[u16](table.Props.Len())
    var plan: [256]u16 = [0; 256]
    Assert(n + 1 <= 256)
    // Every row's properties on the last row: fits only while that row holds at most the inline capacity.
    plan[n] = total
    Assert(PlanFits(plan[..n + 1]) == (table.Props.Len() <= Cast[int](shape.MaxInlineCap)))
    Assert(!PlanFits(plan[..n]))
    Assert(!PlanFits(plan[..n + 2]))
    // A plan past the table, or descending, or not starting at 0.
    plan[n] = total +% 1
    Assert(!PlanFits(plan[..n + 1]))
    plan[n] = total
    plan[1] = total
    plan[2] = 0
    Assert(!PlanFits(plan[..n + 1]))
    plan[0] = 1
    plan[1] = 1
    plan[2] = 1
    Assert(!PlanFits(plan[..n + 1]))
    // RowOf maps every realm.IntrinsicId to its canonical 0..IntrinsicCount-1 table index (1:1 parity).
    Assert(RowOf(realm.IntrinsicId.ObjectProto).Must() == 0 && RowOf(realm.IntrinsicId.Map).IsSome() && RowOf(realm.IntrinsicId.WeakMap).IsSome() && RowOf(realm.IntrinsicId.SharedArrayBuffer).IsSome() && RowOf(realm.IntrinsicId.RegExpStringIteratorProto).Must() == Cast[int](realm.IntrinsicIndex(realm.IntrinsicId.RegExpStringIteratorProto)))
    Assert(WellKnownDisplayName(symbol.WellKnownId.Iterator) == "[Symbol.iterator]")
    Assert(WellKnownDisplayName(symbol.WellKnownId.Dispose) == "[Symbol.dispose]")
    Assert(WellKnownDisplayName(symbol.WellKnownId.AsyncDispose) == "[Symbol.asyncDispose]")
    Assert(SamePropKey(table.PropKey.Symbol(id: symbol.WellKnownId.Species), table.PropKey.Symbol(id: symbol.WellKnownId.Species)))
    Assert(!SamePropKey(table.PropKey.Symbol(id: symbol.WellKnownId.Species), table.PropKey.Name(name: "Symbol.species")))
}
