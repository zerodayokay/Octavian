// Why: native host class structs require compile-time layout validation and descriptor/tracer code generation.
// What: gen Class, which inspects struct T and emits <T>BrandSlots, <T>Trace, and <T>Desc.
// How: recursively checks embedded base: Parent structs for pointer/slice/str safety, computes 8-byte-aligned inline Member offsets, and generates iterative trace visitors.

import std.codegen

/// Validates `N5` safety on field `f` of a native class struct (rejecting raw pointers, refs, slices, and `str`).
CheckNativeClassFieldSafety(g: mut Gen, f: Field, inherited: bool): bool {
    ft := f.Type()
    fk := ft.Kind()
    if fk == TypeKind.RawPtr {
        if inherited {
            g.FailAt(f, "N5: inherited native class struct refuses raw pointer field; use External[T]")
        } else {
            g.FailAt(f, "N5: native class struct refuses raw pointer field; use External[T]")
        }
        return false
    }
    if fk == TypeKind.Ref {
        if inherited {
            g.FailAt(f, "N5: inherited native class struct refuses borrowed reference field; use Member[T] or External[T]")
        } else {
            g.FailAt(f, "N5: native class struct refuses borrowed reference field; use Member[T] or External[T]")
        }
        return false
    }
    if fk == TypeKind.Slice {
        if inherited {
            g.FailAt(f, "N5: inherited native class struct refuses slice field; use Member[T] or External[T]")
        } else {
            g.FailAt(f, "N5: native class struct refuses slice field; use Member[T] or External[T]")
        }
        return false
    }
    if fk == TypeKind.Scalar && ft.Text() == "str" {
        if inherited {
            g.FailAt(f, "N5: inherited native class struct refuses str field; use Member[T] or External[T]")
        } else {
            g.FailAt(f, "N5: native class struct refuses str field; use Member[T] or External[T]")
        }
        return false
    }
    return true
}

/// Recursively inspects embedded `base: Parent` structs, enforcing `N5` safety on every inherited field,
/// counting inherited inline `Member`/`WeakMember`/scalar slots, recording inherited `WeakMember` bits in
/// `weak_slot_mask`, and appending `visitor.VisitValue` trace statements for inherited strong `Member` slots.
WalkInheritedClassFields(
    g: mut Gen,
    t: Type,
    member_count: mut u32,
    weak_slot_mask: mut u64,
    has_external: mut bool,
    trace_count: mut u32,
    trace_stmts: mut Block,
): bool {
    sfields := t.Fields()
    for fi in 0..sfields.Len() {
        f := sfields[fi]
        if !CheckNativeClassFieldSafety(g, f, true) {
            return false
        }
        ft := f.Type()
        fk := ft.Kind()
        base := StripPrefixAndGenerics(ft.Text())
        if fi == 0 && f.Name() == "base" && fk == TypeKind.Struct {
            if !WalkInheritedClassFields(g, ft, member_count, weak_slot_mask, has_external, trace_count, trace_stmts) {
                return false
            }
            continue
        }
        if base == "External" {
            *has_external = true
            continue
        }
        if base == "Member" || base == "WeakMember" {
            slot_idx := *member_count
            *member_count = slot_idx +% 1
            if base == "WeakMember" {
                if slot_idx >= 64 {
                    g.FailAt(f, "N5: WeakMember slot index exceeds 64-slot weak mask limit")
                    return false
                }
                *weak_slot_mask = *weak_slot_mask | (u64(1) << slot_idx)
            } else {
                *trace_count = *trace_count +% 1
                trace_stmts.Add(quote {
                    visitor.VisitValue($(NativeReadSlotCell)(env, obj_idx, $slot_idx))
                })
            }
            continue
        }
        if fk == TypeKind.Scalar {
            *member_count = *member_count +% 1
            continue
        }
        g.FailAt(f, "N5: unsupported inherited field type in native class struct (use Member[T], WeakMember[T], External[T], or scalar)")
        return false
    }
    return true
}

/// Inspects native class struct `t`, enforces `N5` (recursively across `base: Parent` structs: no raw pointers,
/// borrowed references, slices, `str`, or unsupported nested structs), reads `/// get: <prop>` and `/// set: <prop>`
/// doc directives, wires `WeakMember[T]` to Halo `InstanceWeakRef`-backed weak slots, and emits:
/// - `<T>BrandSlots` (`[]BrandSlotDesc` with `32 + 8*slot` offsets matching, `BrandSlot` ABI)
/// - `<T>Trace` (iterative `NativeTraceFn` visiting every strong `Member` inline slot)
/// - `<T>ClassDesc` (`NativeClassDesc`)
export Class(g: mut Gen, t: Type) {
    if t.Kind() != TypeKind.Struct {
        g.FailOn(t, "N1: octavian.Class requires a struct type")
        return
    }
    ar := g.Arena()
    struct_fields := t.Fields()
    var parent_name: str = ""
    var member_count: u32 = 0
    var weak_slot_mask: u64 = 0
    var has_external := false
    var slot_exprs := quote {}
    var slot_count: u32 = 0
    var trace_stmts := g.Block()
    var trace_count: u32 = 0

    for fi in 0..struct_fields.Len() {
        f := struct_fields[fi]
        if !CheckNativeClassFieldSafety(g, f, false) {
            return
        }
        ft := f.Type()
        fk := ft.Kind()
        base := StripPrefixAndGenerics(ft.Text())
        if fi == 0 && f.Name() == "base" && fk == TypeKind.Struct {
            parent_name = base
            if !WalkInheritedClassFields(g, ft, mut member_count, mut weak_slot_mask, mut has_external, mut trace_count, mut trace_stmts) {
                return
            }
            continue
        }
        if base == "External" {
            has_external = true
            continue
        }
        if base == "Member" || base == "WeakMember" {
            slot_idx := member_count
            member_count = member_count +% 1
            moff := NativeMemberSlotOffset(slot_idx)
            is_weak := base == "WeakMember"
            if is_weak {
                if slot_idx >= 64 {
                    g.FailAt(f, "N5: WeakMember slot index exceeds 64-slot weak mask limit")
                    return
                }
                weak_slot_mask = weak_slot_mask | (u64(1) << slot_idx)
            } else {
                trace_count = trace_count +% 1
                trace_stmts.Add(quote {
                    visitor.VisitValue($(NativeReadSlotCell)(env, obj_idx, $slot_idx))
                })
            }
            doc := f.Doc()
            g_prop := codegen.Directive(doc, "get")
            s_prop := codegen.Directive(doc, "set")
            if g_prop.IsSome() || s_prop.IsSome() {
                prop_name := g_prop else { s_prop else { f.Name() } }
                pname_lit := g.Str(prop_name)
                has_get := g_prop.IsSome()
                has_set := s_prop.IsSome()
                is_ref := !is_weak
                if slot_count > 0 {
                    slot_exprs = slot_exprs.Then(quote { , })
                }
                slot_exprs = slot_exprs.Then(quote {
                    agents.BrandSlotDesc(
                        name: $pname_lit,
                        slot_index: $slot_idx,
                        member_offset: $moff,
                        has_getter: $has_get,
                        has_setter: $has_set,
                        is_ref_slot: $is_ref,
                        is_weak_slot: $is_weak,
                    )
                })
                slot_count = slot_count +% 1
            }
            continue
        }
        if fk == TypeKind.Scalar {
            // Plain value scalar (bool, i32, u32, f64, etc.) exposed as a non-ref BrandSlot if annotated with get/set.
            slot_idx := member_count
            member_count = member_count +% 1
            moff := NativeMemberSlotOffset(slot_idx)
            doc := f.Doc()
            g_prop := codegen.Directive(doc, "get")
            s_prop := codegen.Directive(doc, "set")
            if g_prop.IsSome() || s_prop.IsSome() {
                prop_name := g_prop else { s_prop else { f.Name() } }
                pname_lit := g.Str(prop_name)
                has_get := g_prop.IsSome()
                has_set := s_prop.IsSome()
                if slot_count > 0 {
                    slot_exprs = slot_exprs.Then(quote { , })
                }
                slot_exprs = slot_exprs.Then(quote {
                    agents.BrandSlotDesc(
                        name: $pname_lit,
                        slot_index: $slot_idx,
                        member_offset: $moff,
                        has_getter: $has_get,
                        has_setter: $has_set,
                        is_ref_slot: false,
                        is_weak_slot: false,
                    )
                })
                slot_count = slot_count +% 1
            }
            continue
        }
        g.FailAt(f, "N5: unsupported field type in native class struct (use Member[T], WeakMember[T], External[T], or scalar)")
        return
    }

    tname := StripPrefixAndGenerics(t.Text())
    tname_lit := g.Str(tname)
    pname_lit := g.Str(parent_name)
    slots_ident := g.Ident(ConcatSuffix(ar, tname, "BrandSlots") else {
        g.Fail("N1: Class generator out of memory")
        return
    })
    trace_ident := g.Ident(ConcatSuffix(ar, tname, "Trace") else {
        g.Fail("N1: Class generator out of memory")
        return
    })
    desc_ident := g.Ident(ConcatSuffix(ar, tname, "ClassDesc") else {
        g.Fail("N1: Class generator out of memory")
        return
    })
    trace_unused := if trace_count == 0 {
        quote {
            _ = &*visitor
            _ = env
            _ = obj_idx
        }
    } else {
        quote {}
    }

    g.Emit(quote {
        export const $slots_ident: []agents.BrandSlotDesc = [$slot_exprs]

        export $trace_ident(visitor: mut agents.EmbedderVisitor, env: &agents.NativeEnv, obj_idx: u32) {
            $trace_unused
            $trace_stmts
        }

        export $desc_ident(): agents.NativeClassDesc {
            return agents.NativeClassDesc(
                name: $tname_lit,
                parent_name: $pname_lit,
                member_count: $member_count,
                weak_slot_mask: $weak_slot_mask,
                has_external: $has_external,
                brand_slots: $slots_ident,
                methods: agents.EmptyNativeClassMethods,
                ctor: none,
                trace: some($trace_ident),
            )
        }
    })
}
