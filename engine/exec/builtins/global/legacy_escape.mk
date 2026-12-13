// Why: Annex B escaping handles UTF-16 units rather than Unicode scalars.
// What: Decode bounded runs and encode an individual unit as ASCII escapes.
// How: Use the shared hex table, falling back to literal text on invalid input.

import oct_object.string

/// Return the next run of UTF-16 units, advancing the cursor past complete escapes.
export ReadLegacyChunk(b: []u8, pos: mut string.Pos, out: mut []u16, decode: bool): int {
    var n := 0
    for n < out.Len() && pos.byte < Cast[u64](b.Len()) {
        k := Cast[int](pos.byte)
        if decode && b[k] == Percent && k + EscapeBytes <= b.Len() {
            if b[k + 1] == LowerU && k + LongEscapeBytes <= b.Len() {
                hi := ReadHex(b, k + 2)
                lo := ReadHex(b, k + LongEscapeBytes - 2)
                if hi >= 0 && lo >= 0 {
                    out[n] = (Trunc[u16](hi) << ByteBits) | Trunc[u16](lo)
                    n += 1
                    pos.byte += u64(LongEscapeBytes)
                    continue
                }
            } else {
                byte := ReadHex(b, k + 1)
                if byte >= 0 {
                    out[n] = Trunc[u16](byte)
                    n += 1
                    pos.byte += u64(EscapeBytes)
                    continue
                }
            }
        }
        // On failure consume just the percent itself. A later percent
        // could start a well-formed escape inside the malformed sequence.
        unit := string.UnitAt(b, *pos) else {
            return 0
        }
        out[n] = unit
        n += 1
        *pos = string.Advance(b, *pos, 1)
    }
    return n
}

/// Write one unit as ASCII text into a buffer holding at least LongEscapeBytes bytes.
export EncodeLegacyUnit(unit: u16, buf: mut []u8): int {
    if Cast[int](unit) < ByteCount {
        if (Alphabet[Cast[int](unit)] & LegacyMask) != 0 {
            buf[0] = Trunc[u8](unit)
            return 1
        }
        buf[0] = Percent
        WriteHex(buf, 1, Trunc[u8](unit))
        return EscapeBytes
    }
    buf[0] = Percent
    buf[1] = LowerU
    WriteHex(buf, 2, Trunc[u8](unit >> ByteBits))
    WriteHex(buf, LongEscapeBytes - 2, Trunc[u8](unit))
    return LongEscapeBytes
}
