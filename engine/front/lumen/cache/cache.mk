// Why: reloading unchanged JavaScript or TypeScript source should skip parsing and bytecode generation
// while keeping verification mandatory.
//
// What: Cache keys and shared LUMA header fields.
// How: Hash the source, kind, goal, parse options and build ID. The
// trailer detects corruption. All decoded functions still need verification.

import lumen
import lumen.verify
import oct_base.bits
import prism
import std.hash

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + lumen.Layer() + verify.Layer()
}

/// The running engine's build id: an entry written by another build is a miss, since another
/// build may number opcodes or lay out images differently in ways the verifier cannot see. The caller that owns
/// the cache hook passes it.
export type BuildId = [32]u8

/// A cache key (KeyOf): the host's name for an entry.
export type Key = [32]u8

// The header's fields.
const OffMagic: int = 0
const OffVersion: int = 4
const OffBuild: int = 8
const OffKey: int = 40
const OffCount: int = 72
const OffRoot: int = 76
const TrailerBytes: int = 32

// Function index and tag offsets in a serialized constant entry.
const ConstFnAt: int = 12
const ConstTagAt: int = 28

/// The cache key of `source` compiled as `kind` under `goal` and `opts` by build `build`: BLAKE3 over
/// the Lumen format version, the options that change what Prism and the generator make, the build id and then
/// the source. The source is hashed once, as it streams, with no copy. O(source length).
///
/// With schema lowering against a type index (`opts.vx_type_index`), the key also covers `type_deps`, the parse's
/// `ParseUnit.vx_type_deps`: what the lowering read from the index, not the whole index, so a summary the module
/// never consulted cannot change its key. Such a key is known only after the parse. Without an index pass
/// `prism.VxNoTypeDeps`, which the key then ignores.
export KeyOf(
    source: []u8,
    kind: prism.SourceKind,
    goal: prism.ParseGoal,
    opts: &prism.ParseOptions,
    type_deps: &prism.VxTypeDeps,
    build: &BuildId,
): Key {
    var pre: [40]u8 = [0; 40]
    _ = bits.WriteU32LE(mut pre, 0, lumen.LumenFormatVersion)
    _ = bits.WriteU32LE(mut pre, 4, OptionBits(kind, goal, opts))
    (mut pre[8..40]).CopyFrom(build)
    var st := hash.Blake3State.New()
    st.Bytes(&pre)
    if kind == prism.SourceKind.Tsx || kind == prism.SourceKind.TsxModule {
        st.Bytes(opts.jsx.factory.AsBytes())
        st.Bytes(&[u8(0)])
        st.Bytes(opts.jsx.fragment_factory.AsBytes())
        st.Bytes(&[u8(0)])
        st.Bytes(opts.jsx.import_source.AsBytes())
        st.Bytes(&[u8(0)])
    }
    if opts.velox_schema_lowering {
        if opts.vx_type_index.IsSome() {
            st.Bytes(type_deps)
            var mod_len: [4]u8 = [0; 4]
            _ = bits.WriteU32LE(mut mod_len, 0, Trunc[u32](Cast[u64](opts.vx_module_id.Len())))
            st.Bytes(&mod_len)
            st.Bytes(opts.vx_module_id.AsBytes())
        }
    }
    st.Bytes(source)
    return st.Sum()
}

// The meaning-changing inputs of a compile besides the source, as key bits: the source kind (bits 0 to 2), the
// goal (bits 3 and 4), then forced strictness and the four direct-eval context flags. The stack bounds change
// only whether a compile succeeds, and the atom table's hash key no output, since atom ids are given in first-use
// order (prism AtomTable.Intern). The options are taken apart whole, so a new parse option fails to compile here
// until it is put in the key or named as changing no output.
OptionBits(kind: prism.SourceKind, goal: prism.ParseGoal, opts: &prism.ParseOptions): u32 {
    prism.ParseOptions(strict, stack_limit: _, stack_reserve: _, hash_key: _, allow_new_target, allow_super_prop, allow_super_call, in_class_field_init, experimental_structs, jsx, velox_schema_lowering, vx_type_index, vx_module_id: _, collect_ts_meta: _) := *opts
    k: u32 = match kind {
        prism.SourceKind.Script { 0 }
        prism.SourceKind.Module { 1 }
        prism.SourceKind.TypeScript { 2 }
        prism.SourceKind.TypeScriptModule { 3 }
        prism.SourceKind.Tsx { 4 }
        prism.SourceKind.TsxModule { 5 }
    }
    g: u32 = match goal {
        prism.ParseGoal.ScriptGoal { 0 }
        prism.ParseGoal.ModuleGoal { 1 }
        prism.ParseGoal.EvalGoal { 2 }
        prism.ParseGoal.FunctionGoal { 3 }
    }
    return k | (g << 3) | Bit(strict, 5) | Bit(allow_new_target, 6) | Bit(allow_super_prop, 7) | Bit(allow_super_call, 8) | Bit(in_class_field_init, 9) | Bit(experimental_structs, 10) | Bit(jsx.IsAutomatic(), 11) | Bit(velox_schema_lowering, 12) | Bit(vx_type_index.IsSome(), 13) | Bit(jsx.ssr_template_lowering, 14) | Bit(jsx.ssr_template_defs, 15)
}

// Bit `n` if `on`.
Bit(on: bool, n: u32): u32 {
    return if on { u32(1) << n } else { 0 }
}

// The little-endian u32 at `off` of bytes the caller bounded.
U32At(b: []u8, off: int): u32 {
    return bits.ReadU32LE(b, off) else { 0 }
}
