// Why: A compile against a type index depends only on the answers its schema lowering got from the index, so a
// cache key must cover those answers and nothing else in the index.
// What: `VxTypeDeps`, `VxNoTypeDeps` and the recording `VxIndexResolver` that `ParseSource` reads the index through.
// How: The resolver hashes every answer it gives, in the order the lowering asks: each resolved module id and the
// bytes of each summary it loaded. The lowering is deterministic, so the same answers give the same digest.

import std.hash

/// A digest of what a parse read through `ParseOptions.vx_type_index`: every module id the schema lowering resolved
/// (or failed to) and the bytes of every summary it loaded, in the order it asked. Two indexes that give a parse the
/// same answers give it the same digest, so a summary the parse never consulted cannot change it.
export type VxTypeDeps = [32]u8

/// The `VxTypeDeps` of a parse that read nothing from a type index, or had none.
export const VxNoTypeDeps: VxTypeDeps = [0; 32]

const VxDepsDomainTag: str = "VXTS-DEPS-v1"
const VxDepsResolveTag: u8 = 0x52
const VxDepsLoadTag: u8 = 0x4C
const VxDepsAbsent: u8 = 0
const VxDepsPresent: u8 = 1

// Adapter implementing `VxTypeResolver` over a shared `&VxTypeSummaryIndex` (used by `ParseOptions.vx_type_index`),
// recording each answer it gives into `st`.
view struct VxIndexResolver {
    index: &VxTypeSummaryIndex
    st: hash.Blake3State
    answers: u32
}

// A resolver over `index` that has answered nothing yet.
VxIndexResolver.New(index: &VxTypeSummaryIndex): VxIndexResolver from index {
    var st := hash.Blake3State.New()
    st.Bytes(VxDepsDomainTag.AsBytes())
    return VxIndexResolver(index: index, st: st, answers: 0)
}

// The digest of every answer given so far: `VxNoTypeDeps` when there were none.
VxIndexResolver.Deps(&self): VxTypeDeps {
    if self.answers == 0 {
        return VxNoTypeDeps
    }
    var st := self.st
    VxHashU32LE(mut st, self.answers)
    return st.Sum()
}

// Absorbs `b` with its length in front, so adjacent fields cannot run together.
VxDepsBytes(st: mut hash.Blake3State, b: []u8) {
    VxHashU32LE(st, Trunc[u32](Cast[u64](b.Len())))
    st.Bytes(b)
}

impl VxTypeResolver for VxIndexResolver {
    // Resolutions are recorded as well as loads because loads alone can miss a different answer. The lowering loads a
    // module once, so a specifier that resolves to a module already loaded, or to the root it reads from source, adds
    // no load; two indexes that differ only in which of those it reaches would leave the same loads behind and give
    // different output (`tests_oct_vx38_luma_key_scope.mk` builds one). When the reached declaration is the same,
    // recording it costs one recompile.
    ResolveModuleId(mut self, a: &Arena, referrer_id: str, specifier: str): OutOfMemory!?str from a {
        got := try self.index.ResolveModuleIdReadOnly(a, referrer_id, specifier)
        self.st.Bytes(&[VxDepsResolveTag])
        VxDepsBytes(mut self.st, referrer_id.AsBytes())
        VxDepsBytes(mut self.st, specifier.AsBytes())
        if id := got {
            self.st.Bytes(&[VxDepsPresent])
            VxDepsBytes(mut self.st, id.AsBytes())
        } else {
            self.st.Bytes(&[VxDepsAbsent])
        }
        self.answers = self.answers +% 1
        return got
    }

    LoadTypeSummary(mut self, a: &Arena, module_id: str): OutOfMemory!?VxTypeSummary from a {
        self.st.Bytes(&[VxDepsLoadTag])
        VxDepsBytes(mut self.st, module_id.AsBytes())
        if raw := self.index.GetVxts(module_id) {
            self.st.Bytes(&[VxDepsPresent])
            VxDepsBytes(mut self.st, raw)
        } else {
            self.st.Bytes(&[VxDepsAbsent])
        }
        self.answers = self.answers +% 1
        return try self.index.LoadTypeSummaryReadOnly(a, module_id)
    }
}
