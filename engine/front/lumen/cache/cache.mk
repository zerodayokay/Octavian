// Why: reloading unchanged JavaScript or TypeScript source should skip parsing and bytecode generation
// while keeping verification mandatory.
//
// What: Layer, BuildId, Key, KeyOf, and EntryWriter (New, Seal).
//
// How: computes a BLAKE3 cache key over source bytes, kind, goal, parse options, and build ID, and
// packs serialized trusted images into a length-checked entry whose loaded functions remain unverified
// until VerifyAndPublish runs.

import lumen
import lumen.verify
import oct_base.bits
import prism
import std.hash

// An entry, little-endian:
//
//   offset        bytes  field
//   0             4      magic "LUMN"
//   4             4      Lumen format version (LumenFormatVersion)
//   8             32     engine build id
//   40            32     key (KeyOf)
//   72            4      n, the function count
//   76            4      the root's ordinal: the function the compiled unit's index named
//   80                   the n images, children first as the generator made them; a Function constant names
//                        the ordinal of its function in the entry, not a function index of the writing process
//   end - 32 - 4n 4n     each image's length, in order
//   end - 32      32     trailer: BLAKE3 digest of every byte before it
//
// The trailer detects corruption, not forgery: an entry under the right key is still validated by the verifier.
// Anything else that is not a complete, undamaged entry is a miss and never panics.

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

// "LUMN", read as a little-endian u32.
const Magic: u32 = 0x4E4D_554C

// The header's fields.
const OffMagic: int = 0
const OffVersion: int = 4
const OffBuild: int = 8
const OffKey: int = 40
const OffCount: int = 72
const OffRoot: int = 76
const HeaderBytes: int = 80
const TrailerBytes: int = 32

// Where a Function constant's function index sits in an image's constant entry (image.mk: u32 a), and its tag.
// Function constants are the only place an image names a function index (the scope descriptors and global
// declaration lists the generator writes hold atoms and flags), so they are all an entry renames.
const ConstFnAt: int = 12
const ConstTagAt: int = 28

/// The cache key of `source` compiled as `kind` under `goal` and `opts` by build `build`: BLAKE3 over
/// the Lumen format version, the options that change what Prism and the generator make, the build id and then
/// the source. The source is hashed once, as it streams, with no copy. O(source length).
export KeyOf(source: []u8, kind: prism.SourceKind, goal: prism.ParseGoal, opts: &prism.ParseOptions, build: &BuildId): Key {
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
        if idx := opts.vx_type_index {
            fp := idx.Fingerprint()
            st.Bytes(&fp)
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
    prism.ParseOptions(strict, stack_limit: _, stack_reserve: _, hash_key: _, allow_new_target, allow_super_prop, allow_super_call, in_class_field_init, experimental_structs, jsx, velox_schema_lowering, vx_type_index, vx_module_id: _) := *opts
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

/// Builds the entry of one compile while the generator runs: a RecordSink that hands each record to `inner`, the
/// sink that makes its function as without a cache, and appends the record's image to the entry with its Function
/// constants renamed to ordinals; Seal ends it. On the compile path (a miss) it adds one image write and one copy
/// per function to what `inner` does; it costs the hit path nothing. A Make that fails fails the compile, and a
/// writer whose compile failed is dropped, never sealed.
export view struct EntryWriter[S: lumen.RecordSink] {
    inner: S
    a: &Arena
    // The entry so far: room for the header, then the images.
    out: List[u8]
    // Each image's length, in order.
    lens: List[u32]
    // Each function index `inner` returned, and its ordinal in the entry.
    ordinals: Map[u32, u32]
}

/// A writer over `inner` whose entry is built in `a`.
export EntryWriter[S].New(a: &Arena, inner: S): OutOfMemory!EntryWriter[S] from a, inner {
    var out := List[u8].New(a)
    try out.Resize(HeaderBytes, 0)
    return EntryWriter[S](inner: inner, a: a, out: out, lens: List[u32].New(a), ordinals: Map[u32, u32].New(a))
}

impl[S: lumen.RecordSink] lumen.RecordSink for EntryWriter[S] {
    Make(mut self, rec: &lumen.CodeRecord): lumen.LumenError!u32 {
        fn_index := try self.inner.Make(rec)
        img := try lumen.WriteImage(self.a, rec)
        at := self.out.Len()
        try self.out.Extend(img)
        try self.RenameFunctions(at)
        try self.ordinals.Set(fn_index, Trunc[u32](self.lens.Len()))
        try self.lens.Push(Trunc[u32](img.Len()))
        return fn_index
    }
}

// Renames the Function constants of the image at `at` in the entry from function indexes to ordinals. Only the
// functions made before this one have ordinals yet, so each constant names an earlier ordinal, as Load requires;
// one that names no such function is not this compile's child (BadConstEntry). The image is WriteImage's, so its
// directory is sound.
EntryWriter[S].RenameFunctions(mut self, at: int): lumen.BadConstEntry!void {
    img := self.out.ItemsMut()
    dir := at + lumen.ImageDirOffset + 8 * lumen.ImageSecConsts
    consts := at + int(U32At(img[..], dir))
    count := int(U32At(img[..], dir + 4))
    fn_tag := lumen.ConstTagToU8(lumen.ConstTag.Function)
    for i in 0..count {
        e := consts + i * lumen.ImageConstBytes
        if img[e + ConstTagAt] == fn_tag {
            ordinal := self.ordinals.Get(&U32At(img[..], e + ConstFnAt)) else {
                fail lumen.BadConstEntry
            }
            _ = bits.WriteU32LE(img, e + ConstFnAt, *ordinal)
        }
    }
}

/// Ends the writer: the entry of the compile whose root function `root` is (GenerateScript's result), for `key`
/// and build `build`, in the writer's arena, and the inner sink. The entry is none, so nothing is stored, when
/// `root` names no function made through this writer or the arena runs out. It grows the entry at most once, by
/// the length table and the trailer, and hashes it once.
export EntryWriter[S].Seal(self, root: u32, key: &Key, build: &BuildId): (entry: ?[]u8, inner: S) from self {
    EntryWriter(inner, a: _, out, lens, ordinals) := self
    root_ordinal := ordinals.Get(&root) else {
        return (entry: none, inner)
    }
    var entry := out
    lens_at := entry.Len()
    body := lens_at + 4 * lens.Len()
    entry.Resize(body + TrailerBytes, 0) else {
        return (entry: none, inner)
    }
    bytes := entry.ItemsMut()
    for i in 0..lens.Len() {
        _ = bits.WriteU32LE(bytes, lens_at + 4 * i, lens.Items()[i])
    }
    _ = bits.WriteU32LE(bytes, OffMagic, Magic)
    _ = bits.WriteU32LE(bytes, OffVersion, lumen.LumenFormatVersion)
    (mut bytes[OffBuild..OffBuild + 32]).CopyFrom(build)
    (mut bytes[OffKey..OffKey + 32]).CopyFrom(key)
    _ = bits.WriteU32LE(bytes, OffCount, Trunc[u32](lens.Len()))
    _ = bits.WriteU32LE(bytes, OffRoot, *root_ordinal)
    trailer := hash.Blake3(bytes[0..body])
    (mut bytes[body..]).CopyFrom(&trailer)
    return (entry: some(entry.Done()[..]), inner)
}

// The little-endian u32 at `off` of bytes the caller bounded.
U32At(b: []u8, off: int): u32 {
    return bits.ReadU32LE(b, off) else { 0 }
}
