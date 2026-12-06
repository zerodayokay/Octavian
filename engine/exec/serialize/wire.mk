// Why: structured serialization needs panic-free, bounds-checked encoding and decoding of LEB128 integers, IEEE-754 doubles, and WTF-8 strings.
// What: WireWriter (arena-backed binary emitter) and WireReader (bounds-checked slice reader).
// How: every WireReader method validates remaining length and integer bounds, returning `none` on truncated or malformed input so untrusted streams never panic.

import oct_base.bits
import oct_object.string
import std.simd

/// Growable binary writer into an arena-backed `List[u8]`.
view struct WireWriter {
    buf: List[u8]
}

WireWriter.New(a: &Arena): WireWriter from a {
    return WireWriter(buf: List[u8].New(a))
}

WireWriter.Byte(mut self, b: u8): bool {
    _ = self.buf.Push(b) else {
        return false
    }
    return true
}

WireWriter.Bytes(mut self, src: []u8): bool {
    for i in 0..src.Len() {
        _ = self.buf.Push(src[i]) else {
            return false
        }
    }
    return true
}

WireWriter.U16LE(mut self, v: u16): bool {
    return self.Byte(Trunc[u8](v & 0xFF)) && self.Byte(Trunc[u8]((v >> 8) & 0xFF))
}

WireWriter.U32LE(mut self, v: u32): bool {
    var cur := v
    for _ in 0..4 {
        if !self.Byte(Trunc[u8](cur & 0xFF)) {
            return false
        }
        cur = cur >> 8
    }
    return true
}

WireWriter.U64LE(mut self, v: u64): bool {
    var cur := v
    for _ in 0..8 {
        if !self.Byte(Trunc[u8](cur & 0xFF)) {
            return false
        }
        cur = cur >> 8
    }
    return true
}

WireWriter.F64(mut self, d: f64): bool {
    return self.U64LE(d.Bits())
}

WireWriter.Leb(mut self, v: u64): bool {
    var cur := v
    for {
        var b := Trunc[u8](cur & 0x7F)
        cur = cur >> 7
        if cur != 0 {
            b = b | 0x80
        }
        if !self.Byte(b) {
            return false
        }
        if cur == 0 {
            return true
        }
    }
}

WireWriter.Sleb(mut self, v: i64): bool {
    var cur := v
    for {
        var b := Trunc[u8](bits.I32Bits(Trunc[i32](cur)) & 0x7F)
        sign := (b & 0x40) != 0
        cur = cur >> 7
        done := (cur == 0 && !sign) || (cur == -1 && sign)
        if !done {
            b = b | 0x80
        }
        if !self.Byte(b) {
            return false
        }
        if done {
            return true
        }
    }
}

WireWriter.StrHeaderAndBytes(mut self, src: []u8, ascii: bool): bool {
    hdr := (Cast[u64](src.Len()) << 1) | (if ascii { u64(1) } else { u64(0) })
    return self.Leb(hdr) && self.Bytes(src)
}

/// Bounds-checked binary reader over `[]u8`.
view struct WireReader {
    data: []u8
    pos: int
}

WireReader.New(data: []u8): WireReader from data {
    return WireReader(data: data, pos: 0)
}

WireReader.Remaining(&self): int {
    return self.data.Len() - self.pos
}

WireReader.RemU64(&self): u64 {
    rem := self.Remaining()
    return if rem > 0 { Cast[u64](rem) } else { 0 }
}

WireReader.AtEnd(&self): bool {
    return self.pos >= self.data.Len()
}

WireReader.PeekByte(&self): ?u8 {
    if self.pos >= self.data.Len() {
        return none
    }
    return some(self.data[self.pos])
}

WireReader.ReadByte(mut self): ?u8 {
    if self.pos >= self.data.Len() {
        return none
    }
    b := self.data[self.pos]
    self.pos += 1
    return some(b)
}

WireReader.ReadSlice(mut self, n: int): ?[]u8 from self {
    if n < 0 || n > self.Remaining() {
        return none
    }
    start := self.pos
    self.pos += n
    return some(self.data[start..start + n])
}

WireReader.ReadU16LE(mut self): ?u16 {
    if self.Remaining() < 2 {
        return none
    }
    b0 := u16(self.data[self.pos])
    b1 := u16(self.data[self.pos + 1])
    self.pos += 2
    return some(b0 | (b1 << 8))
}

WireReader.ReadU32LE(mut self): ?u32 {
    if self.Remaining() < 4 {
        return none
    }
    b0 := u32(self.data[self.pos])
    b1 := u32(self.data[self.pos + 1])
    b2 := u32(self.data[self.pos + 2])
    b3 := u32(self.data[self.pos + 3])
    self.pos += 4
    return some(b0 | (b1 << 8) | (b2 << 16) | (b3 << 24))
}

WireReader.ReadU64LE(mut self): ?u64 {
    if self.Remaining() < 8 {
        return none
    }
    v := bits.ReadU64LE(self.data, self.pos) else {
        return none
    }
    self.pos += 8
    return some(v)
}

WireReader.ReadF64(mut self): ?f64 {
    w := self.ReadU64LE() else {
        return none
    }
    return some(f64.FromBits(w))
}

/// Reads an unsigned LEB128 integer (at most 10 bytes, canonical bit width <= 64).
WireReader.ReadLeb(mut self): ?u64 {
    var acc: u64 = 0
    var shift: u64 = 0
    for i in 0..10 {
        b := self.ReadByte() else {
            return none
        }
        if i == 9 {
            // 10th byte may carry only bit 0 (`0` or `1`) with no continuation bit.
            if (b & 0xFE) != 0 {
                return none
            }
            acc = acc | (u64(b) << 63)
            return some(acc)
        }
        acc = acc | (u64(b & 0x7F) << shift)
        if (b & 0x80) == 0 {
            return some(acc)
        }
        shift = shift +% 7
    }
    return none
}

/// Reads an unsigned LEB128 count/length bounded by `max_val` (at most `MaxSafeInt`).
WireReader.ReadLebMax(mut self, max_val: u64): ?u64 {
    v := self.ReadLeb() else {
        return none
    }
    if v > max_val || v > MaxSafeInt {
        return none
    }
    return some(v)
}

/// Reads a signed LEB128 integer and validates that it fits in `i32` (`TagInt32`).
WireReader.ReadSlebI32(mut self): ?i32 {
    var acc: u64 = 0
    var shift: u64 = 0
    for i in 0..5 {
        b := self.ReadByte() else {
            return none
        }
        if i == 4 {
            // 5th byte holds bits 28..31 (low 4 bits) and sign-extension bits 4..6, no continuation bit.
            if (b & 0x80) != 0 {
                return none
            }
            sign_bit := (b & 0x08) != 0
            upper := b & 0x70
            if (sign_bit && upper != 0x70) || (!sign_bit && upper != 0) {
                return none
            }
            acc = acc | (u64(b & 0x0F) << 28)
            return some(bits.U32AsI32(Trunc[u32](acc)))
        }
        acc = acc | (u64(b & 0x7F) << shift)
        if (b & 0x80) == 0 {
            if (b & 0x40) != 0 {
                // Sign-extend from bit (shift + 7) up to 32 bits.
                ext_shift := shift +% 7
                if ext_shift < 32 {
                    acc = acc | (~u64(0) << ext_shift)
                }
            }
            return some(bits.U32AsI32(Trunc[u32](acc)))
        }
        shift = shift +% 7
    }
    return none
}

/// Reads and validates a `str` payload (`leb` `(byte_len << 1) | ascii`, followed by valid WTF-8 bytes).
WireReader.ReadStrBytes(mut self): ?(bytes: []u8, ascii: bool) from self {
    hdr := self.ReadLeb() else {
        return none
    }
    ascii := (hdr & 1) != 0
    byte_len := hdr >> 1
    if byte_len > MaxStringBytes || byte_len > self.RemU64() {
        return none
    }
    bs := self.ReadSlice(Cast[int](byte_len)) else {
        return none
    }
    if ascii {
        if !simd.IsAscii(bs) {
            return none
        }
    } else if !string.Valid(bs) {
        return none
    }
    return some((bytes: bs, ascii: ascii))
}
