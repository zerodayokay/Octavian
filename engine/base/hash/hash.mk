// Why: Provides keyed, collision-resistant 32-bit and 64-bit hashing and per-agent identity hash generation without global state.
// What: `Layer`, `Secret`, `Sip13WithHashKey`, `Sip13Bytes`, `Sip13Str`, `Sip13Bytes64`, `MixU64`/`MixU32`/`MixI32`/`MixF64`, `IdentityHashState`, and `NextIdentityHash`.
// How: Truncates `std.hash.Sip13` keyed by an explicit cluster `Secret`; `MixF64` canonicalizes `-0.0` to `+0.0` and all NaNs to one quiet NaN, while `NextIdentityHash` guarantees a non-zero low 16 bits.

import bits
import std.hash

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer()
}

/// Canonical quiet NaN bit pattern used when normalizing f64 values in MixF64.
const CanonicalNaNBits: u64 = 0x7FF8_0000_0000_0000

/// Cluster-wide 128-bit SipHash-1-3 secret, passed explicitly.
export struct Secret {
    /// Low 64-bit SipHash key word.
    export k0: u64
    /// High 64-bit SipHash key word.
    export k1: u64
}

/// Constructs a Secret from two 64-bit key words.
export Secret.New(k0: u64, k1: u64): Secret {
    return Secret(k0: k0, k1: k1)
}

/// Constructs a Secret from 16 little-endian key bytes, returning none if shorter than 16 bytes.
export Secret.FromBytes(b: []u8): ?Secret {
    if b.Len() < 16 {
        return none
    }
    k0 := bits.ReadU64LE(b, 0) else { return none }
    k1 := bits.ReadU64LE(b, 8) else { return none }
    return some(Secret(k0: k0, k1: k1))
}

/// Converts this Secret into a std.core HashKey.
export Secret.AsHashKey(&self): HashKey {
    return HashKey.Of(self.k0, self.k1)
}

/// Computes SipHash-1-3 of data keyed by a std.core HashKey and truncated to 32 bits.
export Sip13WithHashKey(data: []u8, key: HashKey): u32 {
    return bits.Low32(hash.Sip13(data, key))
}

/// Computes SipHash-1-3 of data keyed by secret and truncated to 32 bits.
export Sip13Bytes(data: []u8, secret: Secret): u32 {
    h := hash.Sip13(data, secret.AsHashKey())
    return bits.Low32(h)
}

/// Computes SipHash-1-3 of string s's UTF-8/WTF-8 bytes keyed by secret, truncated to 32 bits.
export Sip13Str(s: str, secret: Secret): u32 {
    return Sip13Bytes(s.AsBytes(), secret)
}

/// Computes full 64-bit SipHash-1-3 of data keyed by secret.
export Sip13Bytes64(data: []u8, secret: Secret): u64 {
    return hash.Sip13(data, secret.AsHashKey())
}

/// Keyed 64-bit integer mix: SipHash-1-3 of the 8-byte little-endian encoding of v, truncated to 32 bits.
export MixU64(v: u64, secret: Secret): u32 {
    var buf: [8]u8 = [0; 8]
    _ = bits.WriteU64LE(mut buf[0..8], 0, v)
    return Sip13Bytes(buf[0..8], secret)
}

/// Keyed 32-bit unsigned integer mix via 8-byte LE SipHash-1-3.
export MixU32(v: u32, secret: Secret): u32 {
    return MixU64(u64(v), secret)
}

/// Keyed 32-bit signed integer mix via 8-byte LE SipHash-1-3.
export MixI32(v: i32, secret: Secret): u32 {
    return MixU64(u64(bits.I32Bits(v)), secret)
}

/// Keyed f64 mix: normalizes -0.0 to +0.0 and any NaN to canonical NaN, then mixes the 8-byte LE bits.
export MixF64(v: f64, secret: Secret): u32 {
    bits64 := if v != v {
        CanonicalNaNBits
    } else if v == 0.0 {
        u64(0)
    } else {
        v.Bits()
    }
    return MixU64(bits64, secret)
}

/// Per-agent identity hash generator state.
export struct IdentityHashState {
    /// Per-agent seed derived from cluster secret and agent id.
    export seed: u64
    /// Monotonic wrapping counter advanced on each identity hash draw.
    export counter: u64
}

/// Creates an IdentityHashState seeded from agent_id and cluster secret.
export IdentityHashState.New(agent_id: u64, secret: Secret): IdentityHashState {
    s_lo := MixU64(agent_id, secret)
    s_hi := MixU64(agent_id ^ 0x9E37_79B9_7F4A_7C15, secret)
    return IdentityHashState(seed: bits.PackU64(s_hi, s_lo), counter: 0)
}

/// Creates an IdentityHashState directly from a pre-mixed 64-bit seed.
export IdentityHashState.FromSeed(seed: u64): IdentityHashState {
    return IdentityHashState(seed: seed, counter: 0)
}

/// Draws the next 32-bit identity hash from state under secret, guaranteeing (result & 0xFFFF) != 0.
export NextIdentityHash(state: mut IdentityHashState, secret: Secret): u32 {
    next := state.counter +% 1
    state.counter = next
    var buf: [16]u8 = [0; 16]
    _ = bits.WriteU64LE(mut buf[0..16], 0, state.seed)
    _ = bits.WriteU64LE(mut buf[0..16], 8, next)
    var h := Sip13Bytes(buf[0..16], secret)
    if (h & 0xFFFF) == 0 {
        h = h | 1
    }
    return h
}
