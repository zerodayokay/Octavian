// Why: GlobalObject must prioritize script lexical bindings (including TDZ and const) over global dictionary properties and support GlobalCell IC fast paths.
// What: test covering GlobalObject property cells, script_scope shadowing, TDZ/const checks, IC slot fast paths, and prototype updates.
// How: constructs a GlobalObject over a trusted-space environment and verifies read/write status codes across declaration, initialization, shadowing, and deletion.

import cell
import oct_base.hash
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import protector
import shape

test "L1-24 EX8 global object uses VC7 property cells, script_scope consulted first, TDZ, const, and host proto" (sys: &System) {
    Assert(Layer() >= 8)

    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 1_048_576)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    secret := hash.Secret.New(0x1357_9BDF_2468_ACE0, 0x0ECA_8642_FDB9_7531)
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 16, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var deps := try protector.DepTable.New(512, 64)
    defer deps.Release()
    var at := try protector.AssumptionTable.New(&a, 1024, 512)
    defer at.Release()
    host_proto: u64 = 0x7700_0001
    var gobj := try GlobalObject.New(&a, &ss, none, host_proto, 0, 0, secret)
    defer gobj.Release()

    // EX8 shape invariants: InstanceGlobalObject, ShapeFlagExoticGet, host-defined prototype, 0 shape prop slots.
    srec := ss.GetShape(gobj.ShapeId())
    Assert(srec.IsValid() && srec.instance_type == cell.InstanceGlobalObject)
    Assert((srec.flags & shape.ShapeFlagExoticGet) != 0)
    Assert(srec.prop_count == 0)
    Assert(srec.prototype == host_proto && gobj.Prototype() == host_proto)

    // 1. Define a global dictionary property `g1` (key 100) = Int32(10).
    // Shape must remain untouched (`prop_count == 0`); binding lives in `global_dict` as VC7 cell.
    def_g1 := try gobj.DefineGlobalProperty(100, word.BoxInt32(10), shape.AttrDefaultData, 0, mut at, &deps, 1)
    if g1 := def_g1 {
        Assert(g1.cell.state == protector.GlobalCellState.Constant)
        vc_g1 := [g1.cell.validity_cell]
        _ = at.ValidateCode(mut deps, 12, 1, vc_g1[0..1]) else {
            Assert(false)
        }
        Assert(deps.Get(12) == protector.DepValid)
    } else {
        Assert(false)
    }
    Assert(ss.GetShape(gobj.ShapeId()).prop_count == 0)
    Assert(gobj.GlobalPropertyCount() == 1)

    // Reading `g1` via GetBinding finds it in GlobalProperty.
    r_g1 := gobj.GetBinding(100)
    Assert(r_g1.status == GlobalReadStatus.Ok && r_g1.binding == GlobalBindingKind.GlobalProperty)
    Assert(r_g1.val == word.BoxInt32(10))

    // 2. Shadow `g1` (key 100) in `script_scope` with a `let` declaration (`Uninitialized` / TDZ first):
    // script_scope MUST be consulted first (returning TdzReferenceError even though global_dict[100] == 10!).
    Assert(gobj.CanDeclareLexical(100))
    Assert(gobj.DeclareScriptLexical(100, false, mut at) else { false })
    Assert(!gobj.CanDeclareLexical(100))
    r_tdz := gobj.GetBinding(100)
    Assert(r_tdz.status == GlobalReadStatus.TdzReferenceError && r_tdz.binding == GlobalBindingKind.ScriptLexical)
    w_tdz := try gobj.SetBinding(100, word.BoxInt32(20), 0, false, mut at, &deps, 2)
    Assert(w_tdz.status == GlobalWriteStatus.TdzReferenceError)

    // Initialize the `let` binding -> shadowed value is returned while globalThis (`global_dict`) retains 10!
    Assert((try gobj.InitializeScriptLexical(100, word.BoxInt32(200), 0, mut at, &deps, 2)).IsSome())
    r_shadow := gobj.GetBinding(100)
    Assert(r_shadow.status == GlobalReadStatus.Ok && r_shadow.binding == GlobalBindingKind.ScriptLexical)
    Assert(r_shadow.val == word.BoxInt32(200))
    if direct_g := gobj.GetGlobalPropertyCell(100) {
        Assert(direct_g.cell.val == word.BoxInt32(10))
    } else {
        Assert(false)
    }

    // 3. Reassigning a global property (`g2`, key 101) breaks its VC7 cell and updates value without shape changes.
    _ = gobj.DefineGlobalProperty(101, word.BoxInt32(5), shape.AttrDefaultData, 0, mut at, &deps, 3) else { none }
    r_g2_before := gobj.GetBinding(101)
    vc_g2_arr := [r_g2_before.validity_cell]
    _ = at.ValidateCode(mut deps, 15, 1, vc_g2_arr[0..1]) else { Assert(false) }
    Assert(deps.Get(15) == protector.DepValid)

    w_g2 := try gobj.SetBinding(101, word.BoxInt32(6), 0, false, mut at, &deps, 4)
    Assert(w_g2.status == GlobalWriteStatus.Ok && w_g2.validity_cell != r_g2_before.validity_cell)
    Assert(deps.Get(15) == protector.DepInvalid)
    Assert(gobj.GetBinding(101).val == word.BoxInt32(6))

    // 4. `const` binding in script_scope rejects SetBinding with ReadOnlyTypeError; missing non-configurable lexical conflict rejected.
    Assert(gobj.DeclareScriptLexical(102, true, mut at) else { false })
    Assert((try gobj.InitializeScriptLexical(102, word.BoxInt32(99), 0, mut at, &deps, 5)).IsSome())
    w_const := try gobj.SetBinding(102, word.BoxInt32(100), 0, false, mut at, &deps, 5)
    Assert(w_const.status == GlobalWriteStatus.ReadOnlyTypeError)
    Assert(gobj.GetBinding(102).val == word.BoxInt32(99))

    // Non-configurable global property cannot have a colliding top-level lexical binding (GlobalDeclarationInstantiation).
    _ = gobj.DefineGlobalProperty(103, word.BoxInt32(1), shape.AttrEnumerable, 0, mut at, &deps, 6) else { none }
    Assert(!gobj.CanDeclareLexical(103))
    Assert(!gobj.DeleteGlobalProperty(103, mut at, &deps, 6))

    // Configurable global property deletes cleanly while keeping shape prop_count == 0.
    Assert(gobj.DeleteGlobalProperty(101, mut at, &deps, 7))
    Assert(gobj.GetBinding(101).status == GlobalReadStatus.NotDefined)

    // Updating host-defined prototype transitions exotic global shape cleanly.
    Assert(try gobj.SetPrototype(&ss, none, 0x7700_0002))
    Assert(gobj.Prototype() == 0x7700_0002)
    Assert(ss.GetShape(gobj.ShapeId()).prototype == 0x7700_0002)
    Assert(ss.GetShape(gobj.ShapeId()).prop_count == 0)
}
