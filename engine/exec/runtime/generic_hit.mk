// Why: A native fallback need not publish an interpreter frame for an IC hit.
// What: Try non-allocating operations on the staged inputs in operand order.
// How: Decline on a pending poll, a shape mismatch, or any coercion that
// can invoke user code. The regular fallback owns all misses and throws.

import oct_front.spectrum.ops
import oct_heap.word
import oct_object.value
import std.simd

// ECMA-262 IsStrictlyEqual. Flat UTF-8 has a unique representation.
// Ropes, noncanonical forms and slices can use the regular string path.
TryStrictComparison(env: &Env, a: word.Value, b: word.Value): ?bool {
    if word.IsNumber(a) && word.IsNumber(b) { return some(value.NumberEqual(a, b)) }
    if a == b { return some(true) }
    if word.IsBigInt(a) && word.IsBigInt(b) {
        return some(BigIntsEqual(&*env.s, word.RefIndex(a), word.RefIndex(b)))
    }
    if !word.IsString(a) || !word.IsString(b) { return some(false) }
    cl := env.s.Cells()
    x := cl.FlatUtf8Bytes(word.RefIndex(a)) else { return none }
    y := cl.FlatUtf8Bytes(word.RefIndex(b)) else { return none }
    return some(simd.Equal(x, y))
}

/// A read or store is complete only on a checked IC hit. Returning none
/// means the live arguments are unchanged and the full frame can run.
export TryGenericHit(env: mut Env, site: &GenericSite, fn_idx: u32, args: []word.Value): ?word.Value {
    if RayEnvOps.NeedsSafepoint(&*env) { return none }
    pc := site.exit.ins.pc
    op := site.exit.ins.op
    match op {
        ops.Op.GetKeyed {
            if args.Len() == 2 { return RayEnvOps.FastGetKeyedHit(env, fn_idx, pc, args[0], args[1]) }
        }
        ops.Op.SetKeyed {
            if args.Len() == 3 && RayEnvOps.FastSetKeyedHit(env, fn_idx, pc, args[0], args[1], args[2]) {
                return some(word.Undefined)
            }
        }
        ops.Op.GetGlobal {
            if args.Len() == 0 { return RayEnvOps.FastGetGlobalHit(env, fn_idx, pc) }
        }
        ops.Op.SetGlobal {
            if args.Len() == 1 && RayEnvOps.FastSetGlobalHit(env, fn_idx, pc, args[0]) {
                return some(word.Undefined)
            }
        }
        ops.Op.GetNamed | ops.Op.GetNamedOpt {
            if args.Len() == 1 {
                return RayEnvOps.FastGetNamedHit(env, fn_idx, pc, args[0], op == ops.Op.GetNamedOpt)
            }
        }
        ops.Op.SetNamed {
            if args.Len() == 2 && RayEnvOps.FastSetNamedHit(env, fn_idx, pc, args[0], args[1]) {
                return some(word.Undefined)
            }
        }
        ops.Op.DefineNamed {
            if args.Len() == 2 && RayEnvOps.FastDefineNamedHit(env, fn_idx, pc, args[0], args[1]) {
                return some(word.Undefined)
            }
        }
        ops.Op.StrictEq | ops.Op.StrictNe {
            if args.Len() == 2 {
                equal := TryStrictComparison(&*env, args[0], args[1]) else { return none }
                return some(word.BoxBool(equal == (op == ops.Op.StrictEq)))
            }
        }
        ops.Op.ToNumber | ops.Op.ToNumeric {
            if args.Len() == 1 && word.IsNumber(args[0]) { return some(args[0]) }
        }
        _ {}
    }
    return none
}
