// Panic-free WebAssembly binary reader: bounds-checked LEB128 (u32, s32, s64, s33),
// little-endian float/v128 immediates, sub-slice readers, and strict RFC 3629 UTF-8 names.

/// Bounds-checked cursor over a Wasm binary byte slice with original module offset tracking.
export struct BinaryReader {
    /// Underlying byte slice for this reader or sub-section.
    export bytes: []u8
    /// Current read cursor inside `bytes` (`0 <= pos <= bytes.Len()`).
    export pos: int
    /// Byte offset of `bytes[0]` in the enclosing module (for exact error reporting).
    export base_offset: u32
}

/// Creates a `BinaryReader` positioned at byte 0 of `bytes` with `base_offset`.
export BinaryReader.New(bytes: []u8, base_offset: u32): BinaryReader from bytes {
    return BinaryReader(bytes: bytes, pos: 0, base_offset: base_offset)
}

/// Returns the current byte offset in the original module (saturates at `u32` max, never overflows).
export BinaryReader.Offset(&self): u32 {
    if self.pos < 0 {
        return self.base_offset
    }
    sum := Cast[u64](self.base_offset) +% Cast[u64](self.pos)
    if sum > 0xFFFF_FFFF {
        return 0xFFFF_FFFF
    }
    return Trunc[u32](sum)
}

/// Returns the number of unread bytes remaining in this reader.
export BinaryReader.Remaining(&self): int {
    if self.pos < 0 || self.pos >= self.bytes.Len() {
        return 0
    }
    return self.bytes.Len() - self.pos
}

/// Returns true iff no unread bytes remain.
export BinaryReader.IsEof(&self): bool {
    return self.Remaining() == 0
}

/// Peeks the next unread byte without advancing, or returns `none` at EOF.
export BinaryReader.PeekByte(&self): ?u8 {
    if self.pos < 0 || self.pos >= self.bytes.Len() {
        return none
    }
    return some(self.bytes[self.pos])
}

/// Reads and consumes one byte, failing with `WasmDecodeError` on EOF.
export BinaryReader.ReadByte(mut self): WasmDecodeError!u8 {
    if self.pos < 0 || self.pos >= self.bytes.Len() {
        fail WasmDecodeError(offset: self.Offset(), message: "unexpected end")
    }
    b := self.bytes[self.pos]
    self.pos += 1
    return b
}

/// Reads and consumes `n` bytes as a sub-slice borrowing from `self.bytes`, failing on bounds error.
export BinaryReader.ReadBytes(mut self, n: u32): WasmDecodeError![]u8 from self.bytes {
    rem := self.Remaining()
    if Cast[u64](n) > Cast[u64](rem) {
        fail WasmDecodeError(offset: self.Offset(), message: "unexpected end")
    }
    start := self.pos
    end := start + Cast[int](n)
    self.pos = end
    return self.bytes[start..end]
}

/// Consumes `n` bytes and returns a bounded sub-reader preserving exact module byte offsets.
export BinaryReader.SubReader(mut self, n: u32): WasmDecodeError!BinaryReader from self.bytes {
    off := self.Offset()
    slice := try self.ReadBytes(n)
    return BinaryReader(bytes: slice, pos: 0, base_offset: off)
}

/// Reads an unsigned 32-bit LEB128 integer (Wasm Core 2.0 Section 5.2.2, max 5 bytes).
export BinaryReader.ReadU32(mut self): WasmDecodeError!u32 {
    start_off := self.Offset()
    // Fast path for single-byte values (0..127), which dominate Wasm binaries.
    b0 := try self.ReadByte()
    if (b0 & 0x80) == 0 {
        return u32(b0)
    }
    var acc: u32 = u32(b0 & 0x7F)
    var shift: u32 = 7
    for step in 1..5 {
        b := try self.ReadByte()
        if step == 4 {
            if (b & 0x80) != 0 {
                fail WasmDecodeError(offset: start_off, message: "integer representation too long")
            }
            if (b & 0xF0) != 0 {
                fail WasmDecodeError(offset: start_off, message: "integer too large")
            }
            return acc | (u32(b) << 28)
        }
        acc = acc | (u32(b & 0x7F) << shift)
        if (b & 0x80) == 0 {
            return acc
        }
        shift += 7
    }
    fail WasmDecodeError(offset: start_off, message: "integer representation too long")
}

/// Reads a signed 32-bit LEB128 integer (Wasm Core 2.0 Section 5.2.2, max 5 bytes).
export BinaryReader.ReadI32(mut self): WasmDecodeError!i32 {
    start_off := self.Offset()
    b0 := try self.ReadByte()
    if (b0 & 0x80) == 0 {
        var v: u32 = u32(b0)
        if (b0 & 0x40) != 0 {
            v = v | 0xFFFF_FF80
        }
        return Trunc[i32](v)
    }
    var acc: u32 = u32(b0 & 0x7F)
    var shift: u32 = 7
    for step in 1..5 {
        b := try self.ReadByte()
        if step == 4 {
            if (b & 0x80) != 0 {
                fail WasmDecodeError(offset: start_off, message: "integer representation too long")
            }
            // Bit 3 is the sign bit of i32; bits 4..6 must all match bit 3.
            sign_bits := b & 0x78
            if sign_bits != 0x00 && sign_bits != 0x78 {
                fail WasmDecodeError(offset: start_off, message: "integer too large")
            }
            return Trunc[i32](acc | (u32(b & 0x0F) << 28))
        }
        acc = acc | (u32(b & 0x7F) << shift)
        shift += 7
        if (b & 0x80) == 0 {
            if (b & 0x40) != 0 {
                acc = acc | (0xFFFF_FFFF << shift)
            }
            return Trunc[i32](acc)
        }
    }
    fail WasmDecodeError(offset: start_off, message: "integer representation too long")
}

/// Reads a signed 64-bit LEB128 integer (Wasm Core 2.0 Section 5.2.2, max 10 bytes).
export BinaryReader.ReadI64(mut self): WasmDecodeError!i64 {
    start_off := self.Offset()
    b0 := try self.ReadByte()
    if (b0 & 0x80) == 0 {
        var v: u64 = u64(b0)
        if (b0 & 0x40) != 0 {
            v = v | 0xFFFF_FFFF_FFFF_FF80
        }
        return Trunc[i64](v)
    }
    var acc: u64 = u64(b0 & 0x7F)
    var shift: u32 = 7
    for step in 1..10 {
        b := try self.ReadByte()
        if step == 9 {
            if (b & 0x80) != 0 {
                fail WasmDecodeError(offset: start_off, message: "integer representation too long")
            }
            // Bit 0 is the sign bit of i64; bits 1..6 must all match bit 0 (0x00 or 0x7F).
            if b != 0x00 && b != 0x7F {
                fail WasmDecodeError(offset: start_off, message: "integer too large")
            }
            return Trunc[i64](acc | (u64(b & 0x01) << 63))
        }
        acc = acc | (u64(b & 0x7F) << shift)
        shift += 7
        if (b & 0x80) == 0 {
            if (b & 0x40) != 0 {
                acc = acc | (0xFFFF_FFFF_FFFF_FFFF << shift)
            }
            return Trunc[i64](acc)
        }
    }
    fail WasmDecodeError(offset: start_off, message: "integer representation too long")
}

/// Reads a signed 33-bit LEB128 integer (`s33`, max 5 bytes) used for Wasm `blocktype` type indices.
export BinaryReader.ReadS33(mut self): WasmDecodeError!i64 {
    start_off := self.Offset()
    b0 := try self.ReadByte()
    if (b0 & 0x80) == 0 {
        var v: u64 = u64(b0)
        if (b0 & 0x40) != 0 {
            v = v | 0xFFFF_FFFF_FFFF_FF80
        }
        return Trunc[i64](v)
    }
    var acc: u64 = u64(b0 & 0x7F)
    var shift: u32 = 7
    for step in 1..5 {
        b := try self.ReadByte()
        if step == 4 {
            if (b & 0x80) != 0 {
                fail WasmDecodeError(offset: start_off, message: "integer representation too long")
            }
            // Bit 4 (0x10) is the sign bit of s33; bits 5..6 (0x60) must all match bit 4.
            sign_bits := b & 0x70
            if sign_bits == 0x00 {
                return Trunc[i64](acc | (u64(b & 0x0F) << 28))
            }
            if sign_bits == 0x70 {
                v := acc | (u64(b & 0x1F) << 28) | (0xFFFF_FFFF_FFFF_FFFF << 33)
                return Trunc[i64](v)
            }
            fail WasmDecodeError(offset: start_off, message: "integer too large")
        }
        acc = acc | (u64(b & 0x7F) << shift)
        shift += 7
        if (b & 0x80) == 0 {
            if (b & 0x40) != 0 {
                acc = acc | (0xFFFF_FFFF_FFFF_FFFF << shift)
            }
            return Trunc[i64](acc)
        }
    }
    fail WasmDecodeError(offset: start_off, message: "integer representation too long")
}

/// Reads a 4-byte little-endian IEEE 754 `f32` bit pattern without altering NaN payloads.
export BinaryReader.ReadF32Bits(mut self): WasmDecodeError!u32 {
    bs := try self.ReadBytes(4)
    return u32(bs[0]) | (u32(bs[1]) << 8) | (u32(bs[2]) << 16) | (u32(bs[3]) << 24)
}

/// Reads an 8-byte little-endian IEEE 754 `f64` bit pattern without altering NaN payloads.
export BinaryReader.ReadF64Bits(mut self): WasmDecodeError!u64 {
    bs := try self.ReadBytes(8)
    lo := u64(bs[0]) | (u64(bs[1]) << 8) | (u64(bs[2]) << 16) | (u64(bs[3]) << 24)
    hi := u64(bs[4]) | (u64(bs[5]) << 8) | (u64(bs[6]) << 16) | (u64(bs[7]) << 24)
    return lo | (hi << 32)
}

/// Reads 16 raw bytes representing a little-endian `v128` SIMD constant or shuffle mask.
export BinaryReader.ReadV128(mut self): WasmDecodeError![16]u8 {
    bs := try self.ReadBytes(16)
    var out: [16]u8 = [0; 16]
    for i in 0..16 {
        out[i] = bs[i]
    }
    return out
}

/// Validates strict RFC 3629 UTF-8: rejects overlong encodings, UTF-16 surrogates (0xD800..0xDFFF),
/// truncated sequences, and code points above U+10FFFF.
export IsValidUtf8(bytes: []u8): bool {
    n := bytes.Len()
    var i := 0
    for i < n {
        b0 := bytes[i]
        if b0 < 0x80 {
            i += 1
            continue
        }
        if b0 >= 0xC2 && b0 <= 0xDF {
            if i + 1 >= n {
                return false
            }
            b1 := bytes[i + 1]
            if b1 < 0x80 || b1 > 0xBF {
                return false
            }
            i += 2
            continue
        }
        if b0 == 0xE0 {
            if i + 2 >= n {
                return false
            }
            b1 := bytes[i + 1]
            b2 := bytes[i + 2]
            if b1 < 0xA0 || b1 > 0xBF || b2 < 0x80 || b2 > 0xBF {
                return false
            }
            i += 3
            continue
        }
        if (b0 >= 0xE1 && b0 <= 0xEC) || (b0 >= 0xEE && b0 <= 0xEF) {
            if i + 2 >= n {
                return false
            }
            b1 := bytes[i + 1]
            b2 := bytes[i + 2]
            if b1 < 0x80 || b1 > 0xBF || b2 < 0x80 || b2 > 0xBF {
                return false
            }
            i += 3
            continue
        }
        if b0 == 0xED {
            if i + 2 >= n {
                return false
            }
            b1 := bytes[i + 1]
            b2 := bytes[i + 2]
            // Reject UTF-16 surrogates U+D800..U+DFFF (0xED 0xA0..0xBF ...).
            if b1 < 0x80 || b1 > 0x9F || b2 < 0x80 || b2 > 0xBF {
                return false
            }
            i += 3
            continue
        }
        if b0 == 0xF0 {
            if i + 3 >= n {
                return false
            }
            b1 := bytes[i + 1]
            b2 := bytes[i + 2]
            b3 := bytes[i + 3]
            if b1 < 0x90 || b1 > 0xBF || b2 < 0x80 || b2 > 0xBF || b3 < 0x80 || b3 > 0xBF {
                return false
            }
            i += 4
            continue
        }
        if b0 >= 0xF1 && b0 <= 0xF3 {
            if i + 3 >= n {
                return false
            }
            b1 := bytes[i + 1]
            b2 := bytes[i + 2]
            b3 := bytes[i + 3]
            if b1 < 0x80 || b1 > 0xBF || b2 < 0x80 || b2 > 0xBF || b3 < 0x80 || b3 > 0xBF {
                return false
            }
            i += 4
            continue
        }
        if b0 == 0xF4 {
            if i + 3 >= n {
                return false
            }
            b1 := bytes[i + 1]
            b2 := bytes[i + 2]
            b3 := bytes[i + 3]
            // Reject code points > U+10FFFF (0xF4 0x90..0xBF ...).
            if b1 < 0x80 || b1 > 0x8F || b2 < 0x80 || b2 > 0xBF || b3 < 0x80 || b3 > 0xBF {
                return false
            }
            i += 4
            continue
        }
        return false
    }
    return true
}

/// Reads a length-prefixed Wasm UTF-8 `name` (Section 5.2.4) as a `str` borrowing from `self.bytes`.
export BinaryReader.ReadName(mut self): WasmDecodeError!str from self.bytes {
    start_off := self.Offset()
    n := try self.ReadU32()
    if n > MaxNameBytes {
        fail WasmDecodeError(offset: start_off, message: "name too long")
    }
    raw := try self.ReadBytes(n)
    if !IsValidUtf8(raw) {
        fail WasmDecodeError(offset: start_off, message: "malformed UTF-8 encoding")
    }
    s := str.From(raw) else {
        fail WasmDecodeError(offset: start_off, message: "malformed UTF-8 encoding")
    }
    return s
}

/// Reads a Wasm `valtype` byte, rejecting `v128` when `allow_simd` is false.
export BinaryReader.ReadValType(mut self, allow_simd: bool): WasmDecodeError!ValType {
    off := self.Offset()
    b := try self.ReadByte()
    vt := ValType.FromByte(b) else {
        fail WasmDecodeError(offset: off, message: "malformed value type")
    }
    if vt == ValType.V128 && !allow_simd {
        fail WasmDecodeError(offset: off, message: "SIMD v128 value type not enabled")
    }
    return vt
}

/// Reads a Wasm `reftype` byte (`0x70` funcref or `0x6F` externref).
export BinaryReader.ReadRefType(mut self): WasmDecodeError!RefType {
    off := self.Offset()
    b := try self.ReadByte()
    rt := RefType.FromByte(b) else {
        fail WasmDecodeError(offset: off, message: "malformed reference type")
    }
    return rt
}

/// Reads a Wasm `blocktype` immediate (`0x40`, single `valtype`, or non-negative `s33` type index).
export BinaryReader.ReadBlockType(mut self, allow_simd: bool): WasmDecodeError!BlockType {
    off := self.Offset()
    b0 := self.PeekByte() else {
        fail WasmDecodeError(offset: off, message: "unexpected end")
    }
    if b0 == 0x40 {
        _ = try self.ReadByte()
        return BlockType.Empty
    }
    if vt := ValType.FromByte(b0) {
        _ = try self.ReadByte()
        if vt == ValType.V128 && !allow_simd {
            fail WasmDecodeError(offset: off, message: "SIMD v128 block type not enabled")
        }
        return BlockType.Val(val_type: vt)
    }
    idx := try self.ReadS33()
    if idx < 0 {
        fail WasmDecodeError(offset: off, message: "malformed block type")
    }
    return BlockType.TypeIdx(idx: Trunc[u32](idx))
}
