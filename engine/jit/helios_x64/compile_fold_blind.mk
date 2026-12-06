// Why: prevents JIT-sprayed script constants from appearing in clear executable bytes
// by blinding staged constant folds with a per-object cluster secret and auditing storage.
// What: HeliosBlindedFoldArtifact, HeliosRelocatedFold, CompileBlindedHeliosFold,
// CompileReservedBlindedHeliosFold, and HeliosBlindedFoldArtifact.Relocate.
// How: derives a SipHash-1-3 mask key from the cluster seed and reservation index, emits
// masked bytes, verifies relocation bounds, and scans storage for clear constants.

import layout
import oct_base.hash
import oct_heap.trusted
import oct_heap.word
import masm
import masm_x64

/// A staged constant fold whose compiler checked the entire masked template for its script constant.
/// The selected tagged return is this narrow body's only materialized script constant, at W64.
/// Keep the original reservation and check installed authority separately.
export view struct HeliosBlindedFoldArtifact {
    fold: HeliosFoldArtifact
    scalar: i32
}

/// The exact function identity, native template, instruction extent and stack maps.
export HeliosBlindedFoldArtifact.Fold(&self): &HeliosFoldArtifact from self {
    return &self.fold
}

/// Reports whether `bytes` contains this fold's selected scalar constant in clear at W64.
export HeliosBlindedFoldArtifact.HasClearConstant(&self, bytes: []u8): bool {
    return masm.HasScriptConstant(bytes, word.BoxInt32(self.scalar), masm.Width.W64)
}

// "LHF" and the version byte identify the Octavian Helios fold-mask domain.
// Each cluster uses its own seed and issuing table. The prepared allocator does not reuse an index.
// Before index reuse this domain also needs a per-object generation or nonce.
FoldMaskKey(seed: hash.Secret, index: u32): u64 {
    var input: [8]u8 = [0x4C, 0x48, 0x46, 1, 0, 0, 0, 0]
    for i in 0..4 {
        input[4 + i] = Trunc[u8](index >> Trunc[u32](8 * i))
    }
    return hash.Sip13Bytes64(input[..], seed)
}

/// Stages the selected fold with a per-object masked return derived from the issuing table's cluster seed.
/// Audit the entire storage, then audit again after relocation through the artifact.
export CompileBlindedHeliosFold(a: &Arena, table: &trusted.CodeTable, function: u32,
    reservation: &trusted.PreparedCodeObjectReservation, seed: hash.Secret):
    layout.CompileError!HeliosBlindedFoldArtifact from a, reservation {
    (fold, scalar) := try CompileFoldTemplate(a, table, function, reservation, some(seed))
    return try CheckBlindedFold(fold, scalar)
}

/// Compiles the blinded fold from the exclusive Realm owner's exact pending slot and verified image.
export CompileReservedBlindedHeliosFold(a: &Arena, slot: &trusted.PreparedHeliosDepSlot, seed: hash.Secret):
    layout.CompileError!HeliosBlindedFoldArtifact from a, slot {
    (fold, scalar) := try CompileReservedFoldTemplate(a, slot, some(seed))
    return try CheckBlindedFold(fold, scalar)
}

CheckBlindedFold(fold: HeliosFoldArtifact, scalar: i32): layout.CompileError!HeliosBlindedFoldArtifact from fold {
    native := fold.Native()
    storage := native.Storage()
    if storage.Len() <= native.Bytes().Len() || masm.HasScriptConstant(storage, word.BoxInt32(scalar), masm.Width.W64) {
        fail layout.CompileError.Verify()
    }
    return HeliosBlindedFoldArtifact(fold: fold, scalar: scalar)
}

/// A relocated staged fold tied to its verified input, metadata and proposed base address.
export view struct HeliosRelocatedFold {
    artifact: &HeliosBlindedFoldArtifact
    base: u64
    storage: []u8
}

/// The exact compiler artifact used for this relocated copy.
export HeliosRelocatedFold.Artifact(&self): &HeliosBlindedFoldArtifact from self {
    return self.artifact
}

/// The address assumed by every address-dependent relocation.
export HeliosRelocatedFold.Base(&self): u64 {
    return self.base
}

/// The complete relocated and scanned storage, including padding and the pool.
export HeliosRelocatedFold.Storage(&self): []u8 from self {
    return self.storage
}

/// The relocated instruction extent used by the stack maps and unwind metadata.
export HeliosRelocatedFold.Bytes(&self): []u8 from self {
    return self.storage[..self.artifact.fold.Native().Bytes().Len()]
}

/// Relocates and verifies constant blinding on the complete storage for the exact pending reservation.
/// Both EnterRay tails use the same destination and every shim uses the same region table.
/// The installer must own those addresses and recheck the pending identity under its code lock.
export HeliosBlindedFoldArtifact.Relocate(&self, a: &Arena, base: u64,
    shim_table: u64, enter_ray: u64, reach: &masm_x64.Reach): layout.CompileError!HeliosRelocatedFold from a, self {
    if !self.fold.Reservation().MatchesPendingHeliosRay(self.fold.FunctionIndex(), self.fold.Image()) {
        fail layout.CompileError.Verify()
    }
    native := self.fold.Native()
    storage := native.Storage()
    code_len := native.Bytes().Len()
    relocs := native.Relocs()
    size := Trunc[u64](storage.Len())
    shim_size := u64(8 * masm.ShimCount)
    max_addr: u64 = 0xFFFF_FFFF_FFFF_FFFF
    if base == 0 || base < reach.chunk || base - reach.chunk > reach.chunk_len ||
        size > reach.chunk_len - (base - reach.chunk) || reach.chunk_len > max_addr - reach.chunk ||
        enter_ray == 0 || shim_table == 0 || shim_table % 8 != 0 || shim_table > max_addr - shim_size {
        fail layout.CompileError.Verify()
    }
    end := base + size
    shim_end := shim_table + shim_size
    if (base < shim_end && shim_table < end) || (base <= enter_ray && enter_ray < end) ||
        (shim_table <= enter_ray && enter_ray < shim_end) {
        fail layout.CompileError.Verify()
    }

    index := self.fold.Reservation().Index()
    // Match the descriptor, three dependency compares, four mapped shim calls and the two Ray tails.
    expected := [
        (kind: masm_x64.RelocKind.Imm32CodeObject, arg: index, end: native.frame.descriptor),
        (kind: masm_x64.RelocKind.Imm32CodeObject, arg: index, end: 0),
        (kind: masm_x64.RelocKind.Imm32CodeObject, arg: index, end: native.slow + 6),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.Validate.Slot(), end: native.validate_return),
        (kind: masm_x64.RelocKind.Imm32CodeObject, arg: index, end: 0),
        (kind: masm_x64.RelocKind.SharedStub, arg: masm.SharedStubId.EnterRay.Id(), end: native.detour_jump + 5),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.Interrupt.Slot(), end: native.cold_returns[0]),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.StackRangeError.Slot(), end: native.cold_returns[1]),
        (kind: masm_x64.RelocKind.SharedStub, arg: masm.SharedStubId.EnterRay.Id(), end: native.cold_unwind.depth_start),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.DepthRangeError.Slot(), end: native.cold_returns[2]),
    ]
    var targets: [10]u64 = [0; 10]
    if relocs.Len() != expected.Len() {
        fail layout.CompileError.Verify()
    }
    var prev_end := 0
    for i, r in relocs {
        site := expected[i]
        field := int(r.at)
        field_end := field + 4
        if r.kind != site.kind || r.arg != site.arg || r.aux != 0 || field < prev_end || field_end > code_len ||
            (site.end != 0 && field_end != site.end) {
            fail layout.CompileError.Verify()
        }
        prev_end = field_end
        if r.kind == masm_x64.RelocKind.Imm32CodeObject {
            targets[i] = u64(index)
            continue
        }
        target := if r.kind == masm_x64.RelocKind.ShimSlot { shim_table + u64(r.arg) * 8 } else { enter_ray }
        pc := base + Trunc[u64](field_end)
        // A staged placement is a linear address range, including for targets close across the u64 wrap.
        outside := if target >= pc { target - pc > 0x7FFF_FFFF } else { pc - target > 0x8000_0000 }
        if outside {
            fail layout.CompileError.Reach()
        }
        targets[i] = target
    }
    var bytes := a.Slice[u8](storage.Len()) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    bytes.CopyFrom(storage)
    try masm_x64.Relocate(bytes, base, relocs, targets[..], reach)
    if masm.HasScriptConstant(bytes[..], word.BoxInt32(self.scalar), masm.Width.W64) {
        fail layout.CompileError.Verify()
    }
    return HeliosRelocatedFold(artifact: self, base: base, storage: bytes[..])
}
