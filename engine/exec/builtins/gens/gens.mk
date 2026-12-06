// Why: Validate intrinsic and property tables at compile time and generate the realm-installation module so table drift or oversized layouts fail the build.
// What: `Layer`, `InstallerFuel`, `EmitInstaller`, `MethodCall`, `PropNativeCount`, and table validators (`CheckIntrinsics`, `CheckProps`, `CheckGlobals`, `HasOwnProp`, `CheckProp`, `RowOf`, `SamePropKey`, `PropNatives`).
// How: Checks 1:1 parity between `realm.IntrinsicId` and `table.Intrinsics`, acyclic prototypes, ascending property holders, and inline slot bounds, then emits `PropStart`, `Natives`, `InstallRealm`, `Install`, and `CheckInstall`.

import builtins.table
import runtime
import oct_heap.trusted
import oct_object.realm
import oct_object.shape
import oct_platform.vm

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + table.Layer()
}

/// Fuel budget for the installer code generator.
export const InstallerFuel: int = 60_000_000

/// The installer generator: checks 1:1 comptime parity between `realm.IntrinsicId` and
/// `table.Intrinsics`, validates the property/global tables, and emits into `oct_exec.builtins/install` the plan of
/// each made intrinsic's property rows, `Natives` (every native the table names, in the order `Installer.Run` numbers
/// them: the function intrinsics' in row order, then the method rows' in row order, then the globals'), `Install`,
/// which runs `Installer.Run` over the plan, and `CheckInstall` (`Installer.Check`). Every check fails the
/// gen line, so a table that would install wrongly or drift from `realm.IntrinsicId` never compiles. `intrinsic_id` is
/// `realm.IntrinsicId`, `installer` is `Installer`, `heap` `IntrinsicHeap`, and `native` `runtime.NativeFn`.
export EmitInstaller(g: mut Gen, intrinsic_id: Type, installer: Type, heap: Type, native: Type) {
    if !CheckIntrinsics(g, intrinsic_id) || !CheckProps(g) || !CheckGlobals(g) {
        return
    }
    rows := table.Intrinsics.Len()
    var entries := quote { 0 }
    var p := 0
    for k in 0..rows {
        // Row k's properties run to the first row of a later holder (CheckProps: holders ascend and are made).
        id := table.Intrinsics[k].id
        for p < table.Props.Len() && table.Props[p].holder == id {
            p = p + 1
        }
        entries = entries.Then(quote { , $(p) })
    }
    var calls := g.Block()
    var count := 0
    for row in table.Intrinsics {
        match row.form {
            .Function(call) {
                calls.Add(quote { $call, })
                count = count + 1
            }
            _ {}
        }
    }
    for row in table.Props {
        for opt in PropNatives(row.prop.value) {
            if call := opt {
                calls.Add(quote { $call, })
                count = count + 1
            }
        }
    }
    for prop in table.Globals {
        for opt in PropNatives(prop.value) {
            if call := opt {
                calls.Add(quote { $call, })
                count = count + 1
            }
        }
    }
    // The plan and the natives are names the output declares, so they are spliced too.
    prop_start := g.Ident("PropStart")
    natives := g.Ident("Natives")
    install_realm := g.Ident("InstallRealm")
    run := installer.Name()
    heap_t := heap.Name()
    native_t := native.Name()
    g.Emit(quote {
        /// Layer witness emitted into the generated install module.
        export Layer(): int {
            return 1
        }

        /// Row k of `table.Intrinsics` owns the properties `table.Props[PropStart[k]..PropStart[k + 1]]`.
        export const $prop_start: [$(rows + 1)]u16 = [$entries]

        /// The table's natives, in the order `Install` numbers them; the cluster registers them first, so
        /// native `i` is function entry `NativeTable.Index(i)`.
        export const $natives: [$count]$native_t = [
            $calls
        ]

        /// Installs intrinsics and global bindings on a secondary realm using `ctx`.
        export $install_realm(ctx: mut realm.RealmInstallCtx, r: mut realm.Realm): vm.Error!void {
            try $run.RunRealmCtx(ctx, r, $prop_start[..])
        }

        /// Installs the table's intrinsics and default global bindings into fresh realm `r`,
        /// where `types` is the cluster's instance-type table. Called during realm creation.
        export Install[H: $heap_t](h: mut H, ss: &shape.ShapeSpace, types: &trusted.InstanceTypeTable, r: mut realm.Realm): vm.Error!void {
            r.SetInstallFn(some($install_realm))
            try $run.Run(h, ss, types, r, $prop_start[..])
        }

        /// Verifies realm `r` against `table`; returns true iff all intrinsics, slots, and globals match.
        export CheckInstall[H: $heap_t](h: mut H, ss: &shape.ShapeSpace, types: &trusted.InstanceTypeTable, r: &realm.Realm): bool {
            return $run.Check(h, ss, types, r, $prop_start[..])
        }
    })
}

/// Returns the up-to-two natives contributed by `v` (one for a method, getter/setter for an accessor).
PropNatives(v: table.PropValue): [2]?runtime.NativeFn {
    return match v {
        .Method(call) { [some(call), none] }
        .Accessor(get, set) { [get, set] }
        _ { [none, none] }
    }
}

/// The native of a method row, or none for another value.
export MethodCall(v: table.PropValue): ?runtime.NativeFn {
    return match v {
        .Method(call) { some(call) }
        _ { none }
    }
}

/// The number of natives a property row contributes to `Natives` (1 for a method, 0..2 for an accessor).
export PropNativeCount(v: table.PropValue): int {
    return match v {
        .Method(call: _) { 1 }
        .Accessor(get, set) { (if get.IsSome() { 1 } else { 0 }) + (if set.IsSome() { 1 } else { 0 }) }
        _ { 0 }
    }
}

/// The row of `table.Intrinsics` that makes `id`, or none when the table does not make it.
RowOf(id: realm.IntrinsicId): ?int {
    for k in 0..table.Intrinsics.Len() {
        if table.Intrinsics[k].id == id {
            return some(k)
        }
    }
    return none
}

/// Checks 1:1 compile-time parity between `realm.IntrinsicId` variants, `realm.IntrinsicCount`, and `table.Intrinsics`:
/// exact count, dense 0..N-1 discriminants in canonical order, valid installer instance types, and acyclic prototype chains.
CheckIntrinsics(g: mut Gen, intrinsic_id: Type): bool {
    variants := intrinsic_id.Variants()
    rows := table.Intrinsics.Len()
    if variants.Len() != Cast[int](realm.IntrinsicCount) {
        g.FailOn(intrinsic_id, "realm.IntrinsicId variant count disagrees with realm.IntrinsicCount")
        return false
    }
    if rows != variants.Len() {
        g.FailOn(intrinsic_id, "table.Intrinsics length disagrees with realm.IntrinsicId variant count (1:1 parity required)")
        return false
    }
    for k in 0..rows {
        row := &table.Intrinsics[k]
        discr := variants[k].Discr() else {
            g.FailOn(intrinsic_id, "realm.IntrinsicId variant missing discriminant")
            return false
        }
        if discr != i64(k) || realm.IntrinsicIndex(row.id) != Trunc[u32](k) {
            g.FailOn(intrinsic_id, "table.Intrinsics row disagrees with realm.IntrinsicId canonical 0..N-1 order")
            return false
        }
        if !LaysOut(InstanceType(row.form)) {
            g.Fail("table.Intrinsics row of an instance type the installer cannot lay out (InitialWord)")
            return false
        }
        // A chain longer than the row count repeats an intrinsic: a cycle.
        var cur := row.proto
        var steps := 0
        for steps <= rows {
            p := cur else {
                break
            }
            at := RowOf(p) else {
                g.Fail("table.Intrinsics prototype is an intrinsic the table does not make")
                return false
            }
            cur = table.Intrinsics[at].proto
            steps = steps + 1
        }
        if steps > rows {
            g.Fail("table.Intrinsics prototype chain has a cycle")
            return false
        }
    }
    return true
}

/// True iff `a` and `b` name the same string or well-known symbol key.
SamePropKey(a: table.PropKey, b: table.PropKey): bool {
    return match a {
        .Name(name: na) {
            match b {
                .Name(name: nb) { na == nb }
                .Symbol(id: _) { false }
            }
        }
        .Symbol(id: ia) {
            match b {
                .Name(name: _) { false }
                .Symbol(id: ib) { ia == ib }
            }
        }
    }
}

/// Checks `table.Props`: each holder is made, holders ascend, no holder repeats a key or has more rows than an
/// intrinsic's inline slots hold (the installer allocates no overflow store), the rows fit the plan's u16 indexes, and
/// each row is one the installer can make.
CheckProps(g: mut Gen): bool {
    if table.Props.Len() > 0xFFFF {
        g.Fail("table.Props has more rows than PropStart's u16 indexes reach")
        return false
    }
    var first := 0
    for p in 0..table.Props.Len() {
        row := &table.Props[p]
        at := RowOf(row.holder) else {
            g.Fail("table.Props row on an intrinsic the table does not make")
            return false
        }
        h := realm.IntrinsicIndex(row.holder)
        if p > 0 {
            prev := realm.IntrinsicIndex(table.Props[p - 1].holder)
            if h < prev {
                g.Fail("table.Props rows must be grouped by holder in intrinsic-number order")
                return false
            }
            if h != prev {
                first = p
            }
        }
        if p - first + Prefix(table.Intrinsics[at].form) >= Cast[int](shape.MaxInlineCap) {
            g.Fail("table.Props has more rows on one holder than shape.MaxInlineCap inline slots")
            return false
        }
        for q in first..p {
            if SamePropKey(table.Props[q].prop.key, row.prop.key) {
                g.Fail("table.Props repeats a key on one holder")
                return false
            }
        }
        if !CheckProp(g, row.holder, &row.prop) {
            return false
        }
    }
    return true
}

/// Checks `table.Globals`: no key repeats, and every row is one the installer can make.
CheckGlobals(g: mut Gen): bool {
    for i in 0..table.Globals.Len() {
        for j in 0..i {
            if SamePropKey(table.Globals[j].key, table.Globals[i].key) {
                g.Fail("table.Globals repeats a key")
                return false
            }
        }
        if !CheckProp(g, realm.IntrinsicId.ObjectProto, &table.Globals[i]) {
            return false
        }
    }
    return true
}

/// Returns true iff `holder` has a non-alias string-keyed own property `name` in `table.Props`.
HasNonAliasProp(holder: realm.IntrinsicId, name: str): bool {
    for p in 0..table.Props.Len() {
        r := &table.Props[p]
        if r.holder != holder {
            continue
        }
        if n := r.prop.key.NameStr() {
            if n == name {
                return match r.prop.value {
                    .Alias(name: _) | .AliasOf(holder: _, name: _) { false }
                    _ { true }
                }
            }
        }
    }
    return false
}

/// Checks one property: only the writable, enumerable and configurable bits, and valid targets.
CheckProp(g: mut Gen, holder: realm.IntrinsicId, prop: &table.Prop): bool {
    if (prop.attrs & ~shape.AttrDefaultData) != 0 {
        g.Fail("a builtin property's attributes may hold only writable, enumerable and configurable")
        return false
    }
    match prop.value {
        .Intrinsic(id) {
            if RowOf(id).IsNone() {
                g.Fail("a builtin property names an intrinsic the table does not make")
                return false
            }
        }
        .Accessor(get, set) {
            if (prop.attrs & shape.AttrWritable) != 0 {
                g.Fail("a builtin accessor property must not be writable")
                return false
            }
            if get.IsNone() && set.IsNone() {
                g.Fail("a builtin accessor property must have a getter or setter")
                return false
            }
            if PropDisplayName(prop.key).AsBytes().Len() > 120 {
                g.Fail("a builtin accessor property's name exceeds the installer buffer")
                return false
            }
        }
        .IntrinsicAccessor(get, set) {
            if (prop.attrs & shape.AttrWritable) != 0 {
                g.Fail("a builtin intrinsic accessor property must not be writable")
                return false
            }
            if get.IsNone() && set.IsNone() {
                g.Fail("a builtin intrinsic accessor property must have a getter or setter")
                return false
            }
            if gid := get {
                if RowOf(gid).IsNone() {
                    g.Fail("a builtin intrinsic accessor getter names an intrinsic the table does not make")
                    return false
                }
            }
            if sid := set {
                if RowOf(sid).IsNone() {
                    g.Fail("a builtin intrinsic accessor setter names an intrinsic the table does not make")
                    return false
                }
            }
        }
        .Alias(name) {
            if !HasNonAliasProp(holder, name) {
                g.Fail("a builtin Alias property target does not exist on its holder")
                return false
            }
        }
        .AliasOf(holder: target_holder, name) {
            if RowOf(target_holder).IsNone() || !HasNonAliasProp(target_holder, name) {
                g.Fail("a builtin AliasOf property target does not exist on its target holder")
                return false
            }
        }
        .Unscopables(names) {
            if names.Len() > Cast[int](shape.MaxInlineCap) {
                g.Fail("a builtin Unscopables object exceeds shape.MaxInlineCap")
                return false
            }
        }
        _ {}
    }
    return true
}
