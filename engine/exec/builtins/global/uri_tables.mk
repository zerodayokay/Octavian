// Why: URI, component and Annex B escaping use different fixed ASCII alphabets.
// What: Byte classifications, hex digit values and shared escape primitives.
// How: Evaluate the lookup tables at compile time. Non-ASCII bytes are never
// unescaped characters, and every invalid hex digit has the same sentinel.

const ByteCount: int = 256
const Percent: u8 = 0x25
const LowerU: u8 = 0x75
const EscapeBytes: int = 3
/// The length of the longest Annex B escape (%uXXXX).
export const LongEscapeBytes: int = 6
const NibbleBits: u8 = 4
const NibbleMask: u8 = 0x0f
const ByteBits: u16 = 8
const InvalidDigit: u8 = 0xff
const HexDigits: str = "0123456789ABCDEF"
const HexLower: str = "0123456789abcdef"
const WordChars: str = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_"
const UriMark: str = "-.!~*'()"
const UriReservedHash: str = ";/?:@&=+$,#"
const AnnexMark: str = "@*+-./"
const ComponentMask: u8 = 1
const ReservedMask: u8 = 1 << 1
const LegacyMask: u8 = 1 << 2
const UriMask: u8 = ComponentMask | ReservedMask

const Alphabet: []u8 = BuildAlphabet(EvalArena()).Must() fuel 1_000_000
const Digits: []u8 = BuildDigits(EvalArena()).Must() fuel 1_000_000

BuildAlphabet(arena: &Arena): OutOfMemory![]u8 from arena {
    t := try arena.Slice[u8](ByteCount)
    for i in 0..ByteCount {
        t[i] = 0
    }
    for c in WordChars.AsBytes() {
        t[Cast[int](c)] = ComponentMask | LegacyMask
    }
    for c in UriMark.AsBytes() {
        t[Cast[int](c)] = ComponentMask
    }
    for c in UriReservedHash.AsBytes() {
        t[Cast[int](c)] = ReservedMask
    }
    for c in AnnexMark.AsBytes() {
        i := Cast[int](c)
        t[i] = t[i] | LegacyMask
    }
    return t[..]
}

BuildDigits(arena: &Arena): OutOfMemory![]u8 from arena {
    t := try arena.Slice[u8](ByteCount)
    for i in 0..ByteCount {
        t[i] = InvalidDigit
    }
    for i in 0..HexDigits.AsBytes().Len() {
        t[Cast[int](HexDigits.AsBytes()[i])] = Trunc[u8](i)
        t[Cast[int](HexLower.AsBytes()[i])] = Trunc[u8](i)
    }
    return t[..]
}

WriteHex(out: mut []u8, k: int, c: u8) {
    out[k] = HexDigits.AsBytes()[Cast[int](c >> NibbleBits)]
    out[k + 1] = HexDigits.AsBytes()[Cast[int](c & NibbleMask)]
}

/// Decode two available hex digits. A negative result means invalid text.
ReadHex(b: []u8, k: int): int {
    hi := Digits[Cast[int](b[k])]
    lo := Digits[Cast[int](b[k + 1])]
    if hi == InvalidDigit || lo == InvalidDigit {
        return -1
    }
    return Cast[int]((hi << NibbleBits) | lo)
}
