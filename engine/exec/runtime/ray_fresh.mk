// A settled literal site specifies the final capacity of the object.
// Consecutive inline data definitions can initialize its slots before
// publication. Stop at the first possible call, alias or unknown transition.

import ic
import oct_front.spectrum.ops
import oct_heap.cage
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
    if sites.Len() == 0 { return none }
    site := &sites[InlineSlot(fn_index, pc, Trunc[u32](sites.Len() - 1))]
    if site.count == 0 || site.megamorphic || site.fn_index != fn_index || site.pc != pc || site.realm_id != env.realm.Id() {
        return none
    }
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
    rec := env.ss.GetShape(sid)
    if !IsPlainRayIcShape(&rec) || rec.instance_type != cell.InstanceOrdinary || rec.internal_words != 0 ||
        rec.inline_cap != alloc.inline_cap || u32(rec.prop_count) != n || rec.realm_subspace != env.realm.Subspace() ||
        alloc.cell_bytes != cage.ObjectHeaderBytes +% u64(alloc.inline_cap) *% Cast[u64](SizeOf[u64]()) {
        return none
    }
    made := TryFreshObject(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx, sid, body[..int(alloc.inline_cap) + 1]) else {
        return none
    }
    // The JIT consumes the shape at NewObject, before any definitions.
    env.jobs.ray_ic.RecordNewObjShape(fn_index, pc, env.realm.Id(), alloc.root_shape)
    env.jobs.ray_ic.last_alloc_site = Trunc[u32](slot)
    env.jobs.ray_ic.has_last_alloc = false
    env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% u64(n)
    return some((value: made, after: at))
}
