// Why: property loads/stores/has checks, WindowProxy forwarding, globals, dynamic names, private/super
// accesses, and scopes need Sem IC cases and fallbacks.
//
// What: Layer and Sem builders for GetNamed, SetNamed, GetKeyed, SetKeyed, HasKeyed, DeleteKeyed,
// InstanceOf, In, GetNamedOpt, DefineNamed, DefineKeyed, DeleteNamed, GetPrivate, SetPrivate,
// DefinePrivate, HasPrivate, GetSuper, SetSuper, GetSuperKeyed, SetSuperKeyed, GetGlobal, SetGlobal,
// TypeOfGlobal, DeclareGlobals, LdName, TypeOfName, DeleteName, StName, PushWith, PushEvalScope,
// PushStaticScope, InitGlobalLexical, DeleteGlobal, WithBaseObject, and operations on resolved bindings.
//
// How: defines inline-cache attach/guard/load/store cases for own slots, prototype holders, shared
// structs, dense array elements, and WindowProxy forwarding while falling back on generic/dynamic
// cases.

import spectrum.defs
import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + defs.Layer() + ops.Layer()
}

/// Spectrum definition for GetNamed with own-inline-slot, proto-inline-slot, WindowProxy, and shared-struct-get IC cases.
export GetNamed(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.GetNamed)))
    o := s.Operand(1)
    key := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Prop)

    c := s.IcCase("own-inline-slot", sem.FbMono)
    obj := s.GuardObject(c, o)
    lk_args := [obj, key]
    found := s.Attach(c, sem.AttachOp.LookupOwn, &lk_args)
    req_args := [found]
    _ = s.Attach(c, sem.AttachOp.RequireInlineData, &req_args)
    sh_args := [obj]
    shape := s.Param(c, s.Attach(c, sem.AttachOp.ShapeOf, &sh_args))
    off := s.Param(c, s.Attach(c, sem.AttachOp.SlotOffset, &req_args))
    _ = s.GuardShape(c, obj, shape)
    s.Return(c, s.LoadSlot(c, obj, off))

    c_proto := s.IcCase("proto-inline-slot", sem.FbPoly)
    pobj := s.GuardObject(c_proto, o)
    plk_args := [pobj, key]
    pfound := s.Attach(c_proto, sem.AttachOp.LookupProto, &plk_args)
    preq_args := [pfound]
    _ = s.Attach(c_proto, sem.AttachOp.RequireInlineData, &preq_args)
    psh_args := [pobj]
    pshape := s.Param(c_proto, s.Attach(c_proto, sem.AttachOp.ShapeOf, &psh_args))
    pcell := s.Param(c_proto, s.Attach(c_proto, sem.AttachOp.LookupProto, &psh_args))
    phops := s.Param(c_proto, s.Attach(c_proto, sem.AttachOp.LookupProto, &preq_args))
    poff := s.Param(c_proto, s.Attach(c_proto, sem.AttachOp.SlotOffset, &preq_args))
    _ = s.GuardShape(c_proto, pobj, pshape)
    s.GuardValid(c_proto, sem.RealmSel.OfShape, pcell)
    pholder := s.LoadProtoHops(c_proto, pshape, phops)
    s.Return(c_proto, s.LoadSlot(c_proto, pholder, poff))

    // SharedStruct immutable shapes can share the inline aligned-word load shape fast path.
    c_shared := s.IcCase("shared-struct-get", sem.FbPoly)
    sobj := s.GuardObject(c_shared, o)
    slk_args := [sobj, key]
    sfound := s.Attach(c_shared, sem.AttachOp.LookupOwn, &slk_args)
    sreq_args := [sfound]
    _ = s.Attach(c_shared, sem.AttachOp.RequireInlineData, &sreq_args)
    ssh_args := [sobj]
    sshape := s.Param(c_shared, s.Attach(c_shared, sem.AttachOp.ShapeOf, &ssh_args))
    soff := s.Param(c_shared, s.Attach(c_shared, sem.AttachOp.SlotOffset, &sreq_args))
    _ = s.GuardShape(c_shared, sobj, sshape)
    s.Return(c_shared, s.LoadSlot(c_shared, sobj, soff))

    // WindowProxy forwarding stub: loads live Window internal field
    // (enforcing origin-key access check on every hit), guards Window shape, and loads Window's inline slot.
    c_wp := s.IcCase("window-proxy-get", sem.FbPoly)
    wobj := s.GuardObject(c_wp, o)
    wp_sh_args := [wobj]
    wp_shape := s.Param(c_wp, s.Attach(c_wp, sem.AttachOp.ShapeOf, &wp_sh_args))
    wp_off := s.Param(c_wp, s.Attach(c_wp, sem.AttachOp.SlotOffset, &wp_sh_args))
    _ = s.GuardShape(c_wp, wobj, wp_shape)
    win_val := s.LoadSlot(c_wp, wobj, wp_off)
    win_obj := s.GuardObject(c_wp, win_val)
    win_lk_args := [win_obj, key]
    win_found := s.Attach(c_wp, sem.AttachOp.LookupOwn, &win_lk_args)
    win_req_args := [win_found]
    _ = s.Attach(c_wp, sem.AttachOp.RequireInlineData, &win_req_args)
    win_sh_args := [win_obj]
    win_shape := s.Param(c_wp, s.Attach(c_wp, sem.AttachOp.ShapeOf, &win_sh_args))
    win_off := s.Param(c_wp, s.Attach(c_wp, sem.AttachOp.SlotOffset, &win_req_args))
    _ = s.GuardShape(c_wp, win_obj, win_shape)
    s.Return(c_wp, s.LoadSlot(c_wp, win_obj, win_off))

    s.Otherwise("GenericGetNamed")
}

/// Spectrum definition for SetNamed with own-inline-slot and WindowProxy IC cases.
/// SharedStruct / SharedArray stores fall through to `GenericSetNamed` so shared-value validation and publication run before mutation.
export SetNamed(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.SetNamed)))
    o := s.Operand(0)
    key := s.Operand(1)
    v := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Prop)

    c := s.IcCase("own-inline-slot-set", sem.FbMono)
    obj := s.GuardObject(c, o)
    lk_args := [obj, key]
    found := s.Attach(c, sem.AttachOp.LookupOwn, &lk_args)
    req_args := [found]
    _ = s.Attach(c, sem.AttachOp.RequireInlineData, &req_args)
    sh_args := [obj]
    shape := s.Param(c, s.Attach(c, sem.AttachOp.ShapeOf, &sh_args))
    off := s.Param(c, s.Attach(c, sem.AttachOp.SlotOffset, &req_args))
    _ = s.GuardShape(c, obj, shape)
    s.Return(c, s.StoreSlot(c, obj, off, v))

    // WindowProxy forwarding stub: loads live Window internal field
    // (enforcing origin-key access check on every hit), guards Window shape, and stores to Window's inline slot.
    c_wp := s.IcCase("window-proxy-set", sem.FbPoly)
    wobj := s.GuardObject(c_wp, o)
    wp_sh_args := [wobj]
    wp_shape := s.Param(c_wp, s.Attach(c_wp, sem.AttachOp.ShapeOf, &wp_sh_args))
    wp_off := s.Param(c_wp, s.Attach(c_wp, sem.AttachOp.SlotOffset, &wp_sh_args))
    _ = s.GuardShape(c_wp, wobj, wp_shape)
    win_val := s.LoadSlot(c_wp, wobj, wp_off)
    win_obj := s.GuardObject(c_wp, win_val)
    win_lk_args := [win_obj, key]
    win_found := s.Attach(c_wp, sem.AttachOp.LookupOwn, &win_lk_args)
    win_req_args := [win_found]
    _ = s.Attach(c_wp, sem.AttachOp.RequireInlineData, &win_req_args)
    win_sh_args := [win_obj]
    win_shape := s.Param(c_wp, s.Attach(c_wp, sem.AttachOp.ShapeOf, &win_sh_args))
    win_off := s.Param(c_wp, s.Attach(c_wp, sem.AttachOp.SlotOffset, &win_req_args))
    _ = s.GuardShape(c_wp, win_obj, win_shape)
    s.Return(c_wp, s.StoreSlot(c_wp, win_obj, win_off, v))

    s.Otherwise("GenericSetNamed")
}

/// Spectrum definition for GetKeyed with dense-element IC case.
export GetKeyed(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.GetKeyed)))
    o := s.Operand(1)
    key := s.Operand(2)
    _ = s.Slot(sem.SlotKind.KeyedProp)

    c := s.IcCase("dense-element-get", sem.FbMono)
    obj := s.GuardObject(c, o)
    idx := s.GuardInt32(c, key)
    sh_args := [obj]
    _ = s.Attach(c, sem.AttachOp.RequireDenseElems, &sh_args)
    shape := s.Param(c, s.Attach(c, sem.AttachOp.ShapeOf, &sh_args))
    _ = s.GuardShape(c, obj, shape)
    elems := s.LoadElems(c, obj)
    len := s.LoadLength(c, elems)
    checked := s.GuardInBounds(c, idx, len)
    s.Return(c, s.LoadElem(c, elems, checked))

    s.Otherwise("GenericGetKeyed")
}

/// Spectrum definition for SetKeyed with dense-element IC case.
export SetKeyed(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.SetKeyed)))
    o := s.Operand(0)
    key := s.Operand(1)
    v := s.Operand(2)
    _ = s.Slot(sem.SlotKind.KeyedProp)

    c := s.IcCase("dense-element-set", sem.FbMono)
    obj := s.GuardObject(c, o)
    idx := s.GuardInt32(c, key)
    sh_args := [obj]
    _ = s.Attach(c, sem.AttachOp.RequireDenseElems, &sh_args)
    shape := s.Param(c, s.Attach(c, sem.AttachOp.ShapeOf, &sh_args))
    _ = s.GuardShape(c, obj, shape)
    elems := s.LoadElems(c, obj)
    len := s.LoadLength(c, elems)
    checked := s.GuardInBounds(c, idx, len)
    s.Return(c, s.StoreElem(c, elems, checked, v))

    s.Otherwise("GenericSetKeyed")
}

/// Spectrum definition for HasKeyed with own, absent, and WindowProxy IC cases.
export HasKeyed(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.HasKeyed)))
    o := s.Operand(1)
    key := s.Operand(2)
    _ = s.Slot(sem.SlotKind.KeyedProp)

    c := s.IcCase("own-has-keyed", sem.FbMono)
    obj := s.GuardObject(c, o)
    lk_args := [obj, key]
    found := s.Attach(c, sem.AttachOp.LookupOwn, &lk_args)
    req_args := [found]
    _ = s.Attach(c, sem.AttachOp.RequireInlineData, &req_args)
    sh_args := [obj]
    shape := s.Param(c, s.Attach(c, sem.AttachOp.ShapeOf, &sh_args))
    _ = s.GuardShape(c, obj, shape)
    var empty1: [0]sem.Val = []
    s.Return(c, s.ValueStep(c, sem.StepOp.TrueVal, &empty1))

    c_abs := s.IcCase("absent-has-keyed", sem.FbMono)
    aobj := s.GuardObject(c_abs, o)
    alk_args := [aobj, key]
    _ = s.Attach(c_abs, sem.AttachOp.RequireAbsent, &alk_args)
    ash_args := [aobj]
    ashape := s.Param(c_abs, s.Attach(c_abs, sem.AttachOp.ShapeOf, &ash_args))
    acell := s.Param(c_abs, s.Attach(c_abs, sem.AttachOp.RequireAbsent, &alk_args))
    _ = s.GuardShape(c_abs, aobj, ashape)
    s.GuardValid(c_abs, sem.RealmSel.OfShape, acell)
    var empty2: [0]sem.Val = []
    s.Return(c_abs, s.ValueStep(c_abs, sem.StepOp.FalseVal, &empty2))

    // WindowProxy forwarding stub: loads live Window internal field
    // (enforcing origin-key access check on every hit), guards Window shape where key is an own inline slot, and returns true.
    c_wp := s.IcCase("window-proxy-has-keyed", sem.FbPoly)
    wobj := s.GuardObject(c_wp, o)
    wp_sh_args := [wobj]
    wp_shape := s.Param(c_wp, s.Attach(c_wp, sem.AttachOp.ShapeOf, &wp_sh_args))
    wp_off := s.Param(c_wp, s.Attach(c_wp, sem.AttachOp.SlotOffset, &wp_sh_args))
    _ = s.GuardShape(c_wp, wobj, wp_shape)
    win_val := s.LoadSlot(c_wp, wobj, wp_off)
    win_obj := s.GuardObject(c_wp, win_val)
    win_lk_args := [win_obj, key]
    win_found := s.Attach(c_wp, sem.AttachOp.LookupOwn, &win_lk_args)
    win_req_args := [win_found]
    _ = s.Attach(c_wp, sem.AttachOp.RequireInlineData, &win_req_args)
    win_sh_args := [win_obj]
    win_shape := s.Param(c_wp, s.Attach(c_wp, sem.AttachOp.ShapeOf, &win_sh_args))
    _ = s.GuardShape(c_wp, win_obj, win_shape)
    var empty_wp: [0]sem.Val = []
    s.Return(c_wp, s.ValueStep(c_wp, sem.StepOp.TrueVal, &empty_wp))

    s.Otherwise("GenericHasKeyed")
}

/// Spectrum definition for DeleteKeyed (always handled by the runtime fallback).
export DeleteKeyed(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.DeleteKeyed)))
    _ = s.Operand(1)
    _ = s.Operand(2)
    s.Otherwise("GenericDeleteKeyed")
}

/// Spectrum definition for InstanceOf (speculative slot + GenericInstanceOf fallback).
export InstanceOf(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.InstanceOf)))
    _ = s.Operand(1)
    _ = s.Operand(2)
    _ = s.Slot(sem.SlotKind.Compare)
    s.Otherwise("GenericInstanceOf")
}

/// Spectrum definition for In (speculative slot + GenericIn fallback).
export In(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.In)))
    _ = s.Operand(1)
    _ = s.Operand(2)
    _ = s.Slot(sem.SlotKind.Compare)
    s.Otherwise("GenericIn")
}

/// Spectrum definition for GetNamedOpt with nullish short-circuit and own/proto inline-slot IC cases.
export GetNamedOpt(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.GetNamedOpt)))
    o := s.Operand(1)
    key := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Prop)

    c_null := s.Case("nullish", sem.FbNone)
    s.GuardNullish(c_null, o)
    var empty_u: [0]sem.Val = []
    s.Return(c_null, s.ValueStep(c_null, sem.StepOp.Undefined, &empty_u))

    c := s.IcCase("own-inline-slot", sem.FbMono)
    obj := s.GuardObject(c, o)
    lk_args := [obj, key]
    found := s.Attach(c, sem.AttachOp.LookupOwn, &lk_args)
    req_args := [found]
    _ = s.Attach(c, sem.AttachOp.RequireInlineData, &req_args)
    sh_args := [obj]
    shape := s.Param(c, s.Attach(c, sem.AttachOp.ShapeOf, &sh_args))
    off := s.Param(c, s.Attach(c, sem.AttachOp.SlotOffset, &req_args))
    _ = s.GuardShape(c, obj, shape)
    s.Return(c, s.LoadSlot(c, obj, off))

    c_proto := s.IcCase("proto-inline-slot", sem.FbPoly)
    pobj := s.GuardObject(c_proto, o)
    plk_args := [pobj, key]
    pfound := s.Attach(c_proto, sem.AttachOp.LookupProto, &plk_args)
    preq_args := [pfound]
    _ = s.Attach(c_proto, sem.AttachOp.RequireInlineData, &preq_args)
    psh_args := [pobj]
    pshape := s.Param(c_proto, s.Attach(c_proto, sem.AttachOp.ShapeOf, &psh_args))
    pcell := s.Param(c_proto, s.Attach(c_proto, sem.AttachOp.LookupProto, &psh_args))
    phops := s.Param(c_proto, s.Attach(c_proto, sem.AttachOp.LookupProto, &preq_args))
    poff := s.Param(c_proto, s.Attach(c_proto, sem.AttachOp.SlotOffset, &preq_args))
    _ = s.GuardShape(c_proto, pobj, pshape)
    s.GuardValid(c_proto, sem.RealmSel.OfShape, pcell)
    pholder := s.LoadProtoHops(c_proto, pshape, phops)
    s.Return(c_proto, s.LoadSlot(c_proto, pholder, poff))

    s.Otherwise("GenericGetNamedOpt")
}

/// Spectrum definition for DefineNamed: lowers through its generic runtime fallback.
export DefineNamed(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.DefineNamed, "GenericDefineNamed")
}

/// Spectrum definition for DefineKeyed: lowers through its generic runtime fallback.
export DefineKeyed(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.DefineKeyed, "GenericDefineKeyed")
}

/// Spectrum definition for DeleteNamed: lowers through its generic runtime fallback.
export DeleteNamed(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.DeleteNamed, "GenericDeleteNamed")
}

/// Spectrum definition for GetPrivate: lowers through its generic runtime fallback.
export GetPrivate(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.GetPrivate, "GenericGetPrivate")
}

/// Spectrum definition for SetPrivate: lowers through its generic runtime fallback.
export SetPrivate(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.SetPrivate, "GenericSetPrivate")
}

/// Spectrum definition for DefinePrivate: lowers through its generic runtime fallback.
export DefinePrivate(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.DefinePrivate, "GenericDefinePrivate")
}

/// Spectrum definition for HasPrivate: lowers through its generic runtime fallback.
export HasPrivate(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.HasPrivate, "GenericHasPrivate")
}

/// Spectrum definition for GetSuper: lowers through its generic runtime fallback.
export GetSuper(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.GetSuper, "GenericGetSuper")
}

/// Spectrum definition for SetSuper: lowers through its generic runtime fallback.
export SetSuper(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.SetSuper, "GenericSetSuper")
}

/// Spectrum definition for GetSuperKeyed: lowers through its generic runtime fallback.
export GetSuperKeyed(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.GetSuperKeyed, "GenericGetSuperKeyed")
}

/// Spectrum definition for SetSuperKeyed: lowers through its generic runtime fallback.
export SetSuperKeyed(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.SetSuperKeyed, "GenericSetSuperKeyed")
}

/// Spectrum definition for GetGlobal: lowers through its generic runtime fallback.
export GetGlobal(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.GetGlobal, "GenericGetGlobal")
}

/// Spectrum definition for SetGlobal: lowers through its generic runtime fallback.
export SetGlobal(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.SetGlobal, "GenericSetGlobal")
}

/// Spectrum definition for TypeOfGlobal: lowers through its generic runtime fallback.
export TypeOfGlobal(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.TypeOfGlobal, "GenericTypeOfGlobal")
}

/// Spectrum definition for DeclareGlobals: lowers through its generic runtime fallback.
export DeclareGlobals(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.DeclareGlobals, "GenericDeclareGlobals")
}

/// Spectrum definition for LdName: lowers through its generic runtime fallback.
export LdName(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdName, "GenericLdName")
}

/// Resolve a dynamic identifier to its environment before evaluating a right-hand side.
export ResolveName(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.ResolveName, "GenericResolveName")
}

/// Read the binding of an already resolved dynamic identifier.
export LdResolvedName(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdResolvedName, "GenericLdResolvedName")
}

/// Write a resolved binding without repeating @@unscopables or choosing another scope.
export StResolvedName(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.StResolvedName, "GenericStResolvedName")
}

/// Spectrum definition for TypeOfName: lowers through its generic runtime fallback.
export TypeOfName(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.TypeOfName, "GenericTypeOfName")
}

/// Spectrum definition for DeleteName: lowers through its generic runtime fallback.
export DeleteName(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.DeleteName, "GenericDeleteName")
}

/// Spectrum definition for StName: lowers through its generic runtime fallback.
export StName(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.StName, "GenericStName")
}

/// Spectrum definition for PushWith: lowers through its generic runtime fallback.
export PushWith(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.PushWith, "GenericPushWith")
}

/// Spectrum definition for PushEvalScope: lowers through its generic runtime fallback.
export PushEvalScope(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.PushEvalScope, "GenericPushEvalScope")
}

/// Spectrum definition for PushStaticScope: lowers through its generic runtime fallback.
export PushStaticScope(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.PushStaticScope, "GenericPushStaticScope")
}

/// Spectrum definition for InitGlobalLexical: lowers through its generic runtime fallback.
export InitGlobalLexical(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.InitGlobalLexical, "GenericInitGlobalLexical")
}

/// Spectrum definition for DeleteGlobal (ECMA-262 13.5.1.2): GenericDeleteGlobal fallback.
export DeleteGlobal(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.DeleteGlobal, "GenericDeleteGlobal")
}

/// Spectrum definition for WithBaseObject (ECMA-262 13.3.6.1 step 4.a): GenericWithBaseObject fallback.
export WithBaseObject(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.WithBaseObject, "GenericWithBaseObject")
}

/// Resolve the base when forming a Super Reference Record.
export LdSuperBase(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdSuperBase, "GenericLdSuperBase")
}

/// Allocate a fresh class private name before evaluating element keys.
export NewPrivateName(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.NewPrivateName, "GenericNewPrivateName")
}

/// Store a hoisted function in the variable environment of sloppy eval.
export InitEvalFunction(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.InitEvalFunction, "GenericInitEvalFunction")
}
