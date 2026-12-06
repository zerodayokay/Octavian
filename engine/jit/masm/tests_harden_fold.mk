// Why: Verifies `EmitBlindedHeliosFold` and `HasScriptConstant` reconstruct blinded scalars, reject degenerate keys or values, and detect clear constants in relocated code and pools.
// What: `FoldTestLoad` and tests for blinded fold `llvm-objdump` disassembly, invalid-key/value refusals, exact-width byte matching, and pool constant detection.
// How: Decodes RIP-relative pool loads from finalized machine code, XORs the operands to verify reconstruction, and exercises `HasScriptConstant` across widths and offsets.

import oct_heap.word
import oct_platform.cpu
import masm_x64

const FoldTestKey: u64 = 0x9123_4567_89AB_CDEF

// Decode the two RIP-relative u64 loads from the finished bytes and execute their mov/xor arithmetic.
FoldTestLoad(bytes: []u8, ip: int, code_len: int): ?u64 {
    target := ip + 7 + int(Le32(bytes, ip + 3))
    if target < code_len || target > bytes.Len() - 8 || target % 8 != 0 {
        return none
    }
    var value: u64 = 0
    for i in 0..8 {
        value |= u64(bytes[target + i]) << Trunc[u64](i * 8)
    }
    return some(value)
}

test "masm L4-25 Helios fold: LLVM and RIP-relative reconstruction" (sys: &System) {
    values := [
        word.BoxInt32(36), word.BoxInt32(-2147483648), word.Box(3.25), word.CanonicalNaN, word.CanonicalPosNaN,
        0x8000_0000_0000_0000, 0, word.Undefined, word.Null, word.False, word.True,
    ]
    for value in values {
        for key in [FoldTestKey, 0x53F1_6BD9_5AC7_24B8] {
            var code := HeliosFrameCode(sys.arena, cpu.FeatureSet.Baseline)
            EmitBlindedHeliosFold(mut code.enc, value, key)
            code.enc.Ret()
            try code.enc.Finish()
            bytes := code.enc.Bytes()
            end := code.enc.CodeLen()
            Assert(end == 15 && bytes.Len() > end && code.enc.Relocs().Len() == 0)
            Assert(HasBytes(bytes, 0, b"\x48\x8B\x05") && HasBytes(bytes, 7, b"\x48\x33\x05"))
            Assert(bytes[14] == 0xC3)
            masked := FoldTestLoad(bytes, 0, end).Must()
            loaded_key := FoldTestLoad(bytes, 7, end).Must()
            Assert(masked == (value ^ key) && loaded_key == key && (masked ^ loaded_key) == value)
            Assert(!HasScriptConstant(bytes, value, Width.W64))
            if value == word.BoxInt32(36) && key == FoldTestKey {
                lines := [
                    "mov\trax, qword ptr [rip + 0x19]",
                    "xor\trax, qword ptr [rip + 0x1a]",
                    "ret",
                ]
                Assert(try CallChecked(sys, bytes, 0, end, lines[..]))
            }
        }
    }
}

test "masm L4-25 Helios fold: refuses degenerate keys and inadmissible return words" (sys: &System) {
    value := word.BoxInt32(36)
    for key in [u64(0), value] {
        var e := masm_x64.Enc.New(sys.arena)
        e.Ret()
        before := e.Offset()
        EmitBlindedHeliosFold(mut e, value, key)
        e.Ret()
        Assert(e.Failure() == Fault.BadForm && e.Offset() == before && e.Bytes().Len() == 0)
        _ = e.Finish() else { continue }
        Assert(false)
    }
    for bad in [word.Exc, word.Term, word.Hole, word.RefBase, 0xFFF9_0001_0000_0024, 0x7FF8_0000_0000_0001, 0xFFF8_0000_0000_0001] {
        var e := masm_x64.Enc.New(sys.arena)
        EmitBlindedHeliosFold(mut e, bad, FoldTestKey)
        Assert(e.Failure() == Fault.BadForm && e.Offset() == 0)
    }
}

test "masm L4-25 Helios fold: clear-byte matching uses the exact width at every offset" {
    value := word.BoxInt32(0x1234_5678)
    Assert(HasScriptConstant(b"\x78\x56\x34\x12", value, Width.W32))
    Assert(HasScriptConstant(b"\xCC\x78\x56\x34\x12", value, Width.W32))
    Assert(!HasScriptConstant(b"\xCC\x78\x56\x34\x12", value, Width.W64))
    Assert(!HasScriptConstant(b"\x78\x56\x34", value, Width.W32))
    Assert(!HasScriptConstant(b"\x78\x56\x34\x11", value, Width.W32))
    Assert(HasScriptConstant(b"", value, Width.W16))
    Assert(HasScriptConstant(b"\xCC\x78\x56\x34\x12\x00\x00\xF9\xFF", value, Width.W64))
    Assert(!HasScriptConstant(b"\xCC\x78\x56\x34\x12\x00\x00\xF9\xFE", value, Width.W64))
}

test "masm L4-25 Helios fold: a clear word can first appear in the relocated pool" (sys: &System) {
    value: word.Value = 0x0000_7F12_1234_5678
    var e := masm_x64.Enc.New(sys.arena)
    EmitBlindedHeliosFold(mut e, value, FoldTestKey)
    e.Ret()
    _ = e.Abs64(masm_x64.RelocKind.Abs64Cluster, 0)
    try e.Finish()
    relocs := e.Relocs()
    Assert(relocs.Len() == 1 && int(relocs[0].at) == e.Bytes().Len() - 8)
    Assert(!HasScriptConstant(e.Bytes(), value, Width.W64))
    Assert(!HasScriptConstant(e.Bytes(), value, Width.W32))
    var bytes := try sys.arena.Slice[u8](e.Bytes().Len())
    bytes.CopyFrom(e.Bytes())
    reach := masm_x64.Reach(chunk: 0, chunk_len: 4096, far: false)
    try masm_x64.Relocate(bytes, 0, relocs, [value][..], &reach)
    Assert(!HasScriptConstant(bytes[..e.CodeLen()], value, Width.W64))
    Assert(HasScriptConstant(bytes[..], value, Width.W64))
    Assert(HasScriptConstant(bytes[..], value, Width.W32))
}
