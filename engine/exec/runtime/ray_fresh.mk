// A settled literal site specifies the final capacity of the object.
// Consecutive inline data definitions can initialize its slots before
// publication. Stop at the first possible call, alias or unknown transition.

import ic
import oct_front.spectrum.ops
import oct_heap.cage
import oct_heap.cx
import oct_heap.word
import oct_object.cell
import oct_object.tuning

// A narrow DefineNamed has four byte operands following the opcode.
const NarrowDefinition: u32 = 5
const LiteralSlots: int = int(tuning.SlackInitialInlineCap)
// Object word 1 precedes the inline slots.
const LiteralWords: int = 1 + LiteralSlots

InlineTarget(env: &Env, fn_index: u32, pc: u32, sid: u32, size: u64, field: u32): ?u32 {
    sites := env.jobs.ray_ic.props.Items()
    slot := ic.LookupPropSlot(sites, fn_index, pc, env.realm.Id(), 0)
    if slot < 0 { return none }
    site := &sites[slot]
    if site.megamorphic { return none }
    for i in 0..int(site.count) {
        e := &site.entries[i]
        if e.shape_id == sid && e.kind == ic.PropKindDefineInline && u64(e.cell_size) == size &&
            u64(e.byte_off) == cell.InlineSlotOffset(0, field) && e.target_shape_id != 0 {
            return some(e.target_shape_id)
        }
    }
    return none
}

/// Initialize a small object and its known inline fields in a fresh
/// nursery cell, with no collection or script. A miss leaves the
/// register window intact for the ordinary allocating path.
export RayEnvOps.TryFreshLiteral(
    env: mut Env, fn_index: u32, pc: u32, d: u32, next: u32,
    code: []u8, regs: &[256]u64,
): ?(value: word.Value, after: u32) {
    if env.jobs.slack_sites.Len() == 0 || env.pk.Pending() { return none }
    slot := ic.SiteSlot(fn_index, pc, SlackSitesMask)
    site := &env.jobs.slack_sites.Items()[slot]
    if !site.valid || site.fn_index != fn_index || site.pc != pc || site.realm_id != env.realm.Id() ||
        !site.tracker.IsSettled() { return none }
    alloc := site.tracker.BeginAlloc()
    if int(alloc.inline_cap) > LiteralSlots { return none }
    var sid := alloc.root_shape
    var at := next
    var n: u32 = 0
    var body: [LiteralWords]u64 = [word.Undefined; LiteralWords]
    body[0] = 0
    for n < u32(alloc.inline_cap) && u64(at) +% u64(NarrowDefinition) < Cast[u64](code.Len()) {
        i := int(at)
        if code[i] != ops.OpCode(ops.Op.DefineNamed) || u32(code[i + 1]) != d { break }
        src := u32(code[i + 3])
        if src == d { break }
        value := regs[int(src)]
        if word.IsSentinel(value) || word.IsInternalSpecial(value) { break }
        target := InlineTarget(&*env, fn_index, at, sid, alloc.cell_bytes, n) else { break }
        body[int(n) + 1] = value
        sid = target
        n += 1
        at = at +% NarrowDefinition
    }
    // A cleared or invalid shape must go through the regular site path.
    shape_ref := env.ss.Table().Ref(sid)
    rec := shape_ref.Header()
    if !IsPlainRayIcType(rec.instance_type, rec.flags) || rec.instance_type != cell.InstanceOrdinary || rec.internal_words != 0 ||
        rec.inline_cap != alloc.inline_cap || u32(rec.prop_count) != n || shape_ref.RealmSubspace() != env.realm.Subspace() ||
        alloc.cell_bytes != cage.ObjectHeaderBytes +% u64(alloc.inline_cap) *% Cast[u64](SizeOf[u64]()) {
        return none
    }
    made := TryFreshObject(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx, sid, body[..int(alloc.inline_cap) + 1]) else {
        return none
    }
    // The JIT consumes the shape at NewObject, before any definitions.
    env.jobs.ray_ic.RecordNewObjShape(fn_index, pc, env.realm.Id(), alloc.root_shape)
    env.jobs.ray_ic.last_alloc_site = Trunc[u32](slot)
    env.s.agent_cx.flags = env.s.agent_cx.flags & ~cx.FlagTrackSlack
    env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% u64(n)
    return some((value: made, after: at))
}

/// Build a short array directly from Ray's live register window. This
/// path cannot collect. A missing root, pending poll, hole or full
/// nursery leaves all registers untouched for the regular frame exit.
export RayEnvOps.TryArrayLiteral(env: mut Env, regs: &[256]u64, dest: u32, first: u32, count: u32): ?word.Value {
    if count > u32(SmallArraySlots) || first > 256 || count > 256 -% first ||
        (dest >= first && dest -% first < count) || env.pk.Pending() || !BuiltinShapesValid(&*env) { return none }
    sid := env.jobs.builtin_shapes.array
    if sid == 0 { return none }
    if count == 0 {
        body := [u64(0), word.BoxInt32(0)]
        return TryFreshObject(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx, sid, &body)
    }
    values := regs[int(first)..int(first +% count)]
    for v in values {
        if word.IsSentinel(v) || word.IsInternalSpecial(v) { return none }
    }
    return TryFreshPackedArray(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx, sid, values)
}
