// Why: Byte codecs use fixed alphabets and never need a branch ladder per character.
// What: Compile-time decoding tables for both Base64 alphabets and mixed-case hex.
// How: Populate every byte with an invalid marker, then install exactly the legal digits.

const CodecByteCount: int = 256
const CodecInvalid: u8 = 0xff
const CodecPad: u8 = 0x3d
const HexUpper: str = "0123456789ABCDEF"
const NibbleBits: u8 = 4
const NibbleMask: u8 = 0x0f
const SextetBits: u8 = 6
const SextetMask: u8 = 0x3f
const PairMask: u8 = 0x03
const Base64Quantum: int = 4
const Base64Group: int = 3
const CodecUnlimited: u64 = 0xffff_ffff_ffff_ffff
const CodecPollBytes: int = Cast[int](PollMask + 1)
const CodecBlock: int = 16 // one 128-bit vector of input bytes

// Bound the work between termination polls, even for a single long ASCII run.
WindowEnd(length: int, at: int): int {
    return if length - at > CodecPollBytes { at + CodecPollBytes } else { length }
}

const Base64Digits: []u8 = BuildDigits(EvalArena(), Base64Std, "").Must() fuel 1_000_000
const Base64UrlDigits: []u8 = BuildDigits(EvalArena(), Base64Url, "").Must() fuel 1_000_000
const HexDigits: []u8 = BuildDigits(EvalArena(), HexLower, HexUpper).Must() fuel 1_000_000

BuildDigits(arena: &Arena, digits: str, alternate: str): OutOfMemory![]u8 from arena {
    t := try arena.Slice[u8](CodecByteCount)
    for i in 0..CodecByteCount {
        t[i] = CodecInvalid
    }
    for i in 0..digits.AsBytes().Len() {
        t[Cast[int](digits.AsBytes()[i])] = Trunc[u8](i)
    }
    for i in 0..alternate.AsBytes().Len() {
        t[Cast[int](alternate.AsBytes()[i])] = Trunc[u8](i)
    }
    return t[..]
}
