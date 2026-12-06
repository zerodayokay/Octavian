// Why: Verifies that Windows `RtlLookupFunctionEntry` and `RtlVirtualUnwind` walk synthetic partial, full, and epilogue JS frames via the registered unwind callback.
// What: One `test` block constructing synthetic code, stack, and `CONTEXT` fixtures and unwinding multi-frame JS calls into an entry stub.
// How: Registers an unwind callback over a 64 KiB private RW region containing hand-built Win64 unwind records and asserts restored nonvolatile registers.

import std.raw

extern RtlLookupFunctionEntry(pc: uint, image: *uint, history: *u8): *u8
extern RtlVirtualUnwind(kind: u32, base: uint, pc: uint, entry: *u8, context: *u8, data: *uint, frame: *uint, captured: *u8): *u8

const MitigationWitnessBytes: u64 = 65536
const MitigationWitnessFunction: uint = 0x100
const MitigationWitnessEnd: uint = 0x300
const MitigationWitnessRow: uint = 0x20
const MitigationWitnessTemplate: uint = 0x40
const MitigationWitnessRejoin: uint = 0x1C0
const MitigationWitnessTail: uint = 0x200
const MitigationWitnessDetour: uint = 0x210
const MitigationWitnessEntry: uint = MitigationWitnessEnd
const MitigationWitnessEntryEnd: uint = 0x500
const MitigationWitnessEntryRow: uint = 0x2C
const MitigationWitnessEntryTemplate: uint = 0x60
const MitigationWitnessEntryTail: uint = 0x480

// amd64 CONTEXT from winnt.h; the fixture overallocates by a word for 16-byte alignment.
const MitigationContextRsp: int = 0x98
const MitigationContextRbp: int = 0xA0
const MitigationContextRip: int = 0xF8
const MitigationContextXmm6: int = 0x200
const MitigationContextGprs: [8]int = [0x90, 0xA0, 0xB0, 0xA8, 0xD8, 0xE0, 0xE8, 0xF0]

MitigationRegValue(i: int): uint {
    return 0xC0DE_0000_0000_0000 + Cast[uint](i)
}

type MitigationTestLookupFn = fn(uint, uint): uint

MitigationTestLookup(pc: uint, ctx: uint): uint {
    _ = ctx
    rva := pc & 0xFFFF
    base := pc & ~Trunc[uint](0xFFFF)
    if rva >= MitigationWitnessFunction && rva < MitigationWitnessEnd {
        return base + MitigationWitnessRow
    }
    if rva >= MitigationWitnessEntry && rva < MitigationWitnessEntryEnd {
        return base + MitigationWitnessEntryRow
    }
    return 0
}

MitigationTestLookupAddr(): u64 {
    f: MitigationTestLookupFn = MitigationTestLookup
    unsafe "invariant: f is an initialized, pointer-width scalar-ABI function value; established by: the typed binding, the fixed x86_64 Windows target, and P-REVPUN" {
        return u64(raw.Read(raw.PtrCast[MitigationTestLookupFn, uint](raw.Of(&f))))
    }
}

// Synthetic CONTEXT inputs at instructions where the frame is partially constructed, live, or nearly returned.
// The code is data in a committed RW page. The OS only reads those bytes and the private stack fixture.
MitigationTryUnwind(base: uint, pc: uint, rsp: uint, rbp: uint, steps: int, caller_rsp: uint, caller_rbp: uint, caller_pc: uint): bool {
    var buf: [157]u64 = [0; 157]
    var image: uint = 0
    var data: uint = 0
    var frame: uint = 0
    unsafe "invariant: the context has a 16-aligned 1248-byte span in buf; caller-supplied registers and the live function table point to the RW code and stack fixtures built by the witness; established by: the checked lookup and the explicit synthetic PCs/spans below" {
        c := raw.FromAddr[u8]((raw.Addr(raw.DataMut(mut buf[..])) +% 15) & ~Trunc[uint](15))
        sp := raw.PtrCast[u8, uint](raw.Offset(c, MitigationContextRsp))
        bp := raw.PtrCast[u8, uint](raw.Offset(c, MitigationContextRbp))
        ip := raw.PtrCast[u8, uint](raw.Offset(c, MitigationContextRip))
        raw.Write(sp, rsp)
        raw.Write(bp, rbp)
        raw.Write(ip, pc)
        for _ in 0..steps {
            control := raw.Read(ip)
            row := if control < base + MitigationWitnessEntry { MitigationWitnessRow } else { MitigationWitnessEntryRow }
            e := RtlLookupFunctionEntry(control, raw.OfMut(mut image), raw.Null[u8]())
            if raw.Addr(e) != base + row || image != base {
                return false
            }
            _ = RtlVirtualUnwind(0, image, control, e, c, raw.OfMut(mut data), raw.OfMut(mut frame), raw.Null[u8]())
        }
        // The stack fixture supplies distinct nonvolatile values for the complete two-frame walk.
        if steps == 2 {
            for i in 0..MitigationContextGprs.Len() {
                if MitigationContextGprs[i] != MitigationContextRbp &&
                    raw.Read(raw.PtrCast[u8, uint](raw.Offset(c, MitigationContextGprs[i]))) != MitigationRegValue(i) {
                    return false
                }
            }
            for i in 0..20 {
                if raw.Read(raw.PtrCast[u8, uint](raw.Offset(c, MitigationContextXmm6 + i * 8))) != MitigationRegValue(8 + i) {
                    return false
                }
            }
        }
        return raw.Read(sp) == caller_rsp && raw.Read(bp) == caller_rbp && raw.Read(ip) == caller_pc
    }
}

// Version 1 entry record for EntryRoute's 328-byte allocation and Win64 unwind saves. tests_unwind_info.mk
// independently verifies the same record against the actual emitter.
MitigationWitnessEntryStore(base: uint, caller_bp: uint, caller_pc: uint) {
    bytes := b"\x01\x9a\x26\x00\x9a\xf8\x13\x00\x90\xe8\x12\x00\x86\xd8\x11\x00\x7c\xc8\x10\x00\x72\xb8\x0f\x00\x68\xa8\x0e\x00\x5e\x98\x0d\x00\x54\x88\x0c\x00\x4a\x78\x0b\x00\x41\x68\x0a\x00\x38\xf4\x12\x00\x30\xe4\x11\x00\x28\xd4\x10\x00\x20\xc4\x0f\x00\x1b\x64\x0e\x00\x16\x74\x0d\x00\x11\x54\x0c\x00\x0c\x34\x0b\x00\x07\x01\x29\x00"
    stub_sp := base + 2064
    unsafe "invariant: the entry row, metadata and NOP instructions are within the committed test page; the entry stack area starts at the JS frame's caller rsp and its saves and return address are entirely in that page; established by: the fixed RVAs and the shared frame's separate two stack words below stub_sp" {
        page := raw.SliceMut(raw.FromAddr[u8](base), 4096)
        (mut page[Cast[int](MitigationWitnessEntry)..Cast[int](MitigationWitnessEntryEnd)]).Fill(0x90)
        tail := Cast[int](MitigationWitnessEntryTail)
        (mut page[tail..tail + 8]).CopyFrom(b"\x48\x81\xC4\x48\x01\x00\x00\xC3")
        at := Cast[int](MitigationWitnessEntryTemplate)
        (mut page[at..at + bytes.Len()]).CopyFrom(bytes)
        raw.Write(raw.FromAddr[u32](base + MitigationWitnessEntryRow), Trunc[u32](MitigationWitnessEntry))
        raw.Write(raw.FromAddr[u32](base + MitigationWitnessEntryRow + 4), Trunc[u32](MitigationWitnessEntryEnd))
        raw.Write(raw.FromAddr[u32](base + MitigationWitnessEntryRow + 8), Trunc[u32](MitigationWitnessEntryTemplate))
        for i in 0..8 {
            raw.Write(raw.FromAddr[uint](stub_sp + 88 + Cast[uint](i * 8)), MitigationRegValue(i))
        }
        raw.Write(raw.FromAddr[uint](stub_sp + 96), caller_bp)
        for i in 0..20 {
            raw.Write(raw.FromAddr[uint](stub_sp + 160 + Cast[uint](i * 8)), MitigationRegValue(8 + i))
        }
        raw.Write(raw.FromAddr[uint](stub_sp + 328), caller_pc)
    }
}

MitigationWitnessStore(base: uint, template: []u8, saved_rbp: uint, return_pc: uint) {
    // Small and large templates both end their prologue before the synthetic body. The exact epilogue is
    // LEA RSP,[RBP+0]; POP RBP; RET. All other bytes can stay NOP: partial unwind uses the offsets.
    unsafe "invariant: the table row, template, prologue/body/epilogue bytes and two stack words occupy disjoint spans entirely within the test's committed RW page; established by: the page commit, the fixed RVAs and the 12/16-byte templates at the call site" {
        page := raw.SliceMut(raw.FromAddr[u8](base), 4096)
        (mut page[Cast[int](MitigationWitnessFunction)..Cast[int](MitigationWitnessEnd)]).Fill(0x90)
        // ADD RSP,40; JMP rel32 to a PC within the same runtime function is a rejoin, not a tail call.
        rejoin := Cast[int](MitigationWitnessRejoin)
        (mut page[rejoin..rejoin + 9]).CopyFrom(b"\x48\x83\xC4\x28\xE9\x4F\xFF\xFF\xFF")
        (mut page[Cast[int](MitigationWitnessTail)..Cast[int](MitigationWitnessTail) + 6]).CopyFrom(b"\x48\x8D\x65\x00\x5D\xC3")
        // Frame tear-down and direct rel32 tail jump, with a target outside this runtime function.
        (mut page[Cast[int](MitigationWitnessDetour)..Cast[int](MitigationWitnessDetour) + 10]).CopyFrom(b"\x48\x8D\x65\x00\x5D\xE9\x00\x01\x00\x00")
        at := Cast[int](MitigationWitnessTemplate)
        (mut page[at..at + template.Len()]).CopyFrom(template)
        raw.Write(raw.FromAddr[u32](base + MitigationWitnessRow), Trunc[u32](MitigationWitnessFunction))
        raw.Write(raw.FromAddr[u32](base + MitigationWitnessRow + 4), Trunc[u32](MitigationWitnessEnd))
        raw.Write(raw.FromAddr[u32](base + MitigationWitnessRow + 8), Trunc[u32](MitigationWitnessTemplate))
        raw.Write(raw.FromAddr[uint](base + 2048), saved_rbp)
        raw.Write(raw.FromAddr[uint](base + 2056), return_pc)
    }
}

test "Win64 OS looks up and unwinds partial, full, and epilogue contexts for bounded JS frames" {
    reservation := VmReserve(MitigationWitnessBytes)
    Assert(reservation.ok)
    if !VmCommit(reservation.addr, 4096).ok {
        _ = VmRelease(reservation.addr, MitigationWitnessBytes)
        Assert(false)
        return
    }
    base := Trunc[uint](reservation.addr)
    if base & 0xFFFF != 0 {
        _ = VmRelease(reservation.addr, MitigationWitnessBytes)
        Assert(false)
        return
    }
    // Registration uses the real Windows callback wrapper; the fixture returns only the row of this reservation.
    table := InstallUnwindCallback(reservation.addr, MitigationWitnessBytes, MitigationTestLookupAddr()) else {
        _ = VmRelease(reservation.addr, MitigationWitnessBytes)
        Assert(false)
        return
    }
    var passed := true
    for case in [
        (size: 8, allocation: 28, info: b"\x01\x1c\x04\x05\x1c\x02\x09\x02\x04\x03\x01\x50"),
        (size: 24, allocation: 28, info: b"\x01\x1c\x04\x05\x1c\x22\x09\x02\x04\x03\x01\x50"),
        (size: 65544, allocation: 75, info: b"\x01\x4B\x05\x05\x4B\x01\x01\x20\x09\x02\x04\x03\x01\x50\x00\x00"),
        (size: 0x7FFF_FFE8, allocation: 75, info: b"\x01\x4B\x06\x05\x4B\x11\xe8\xff\xff\x7f\x09\x02\x04\x03\x01\x50"),
    ] {
        bp := base + 2048
        caller_bp := bp + 256
        caller_pc := base + 0x80
        MitigationWitnessStore(base, case.info, caller_bp, caller_pc)
        start := base + MitigationWitnessFunction
        body_sp := bp - 8 - Cast[uint](case.size)
        rejoin := base + MitigationWitnessRejoin
        tail := base + MitigationWitnessTail
        detour := base + MitigationWitnessDetour
        for state in [
            (pc: start, sp: bp + 8, fp: caller_bp),
            (pc: start + 1, sp: bp, fp: caller_bp),
            (pc: start + 4, sp: bp, fp: bp),
            (pc: start + 9, sp: bp - 8, fp: bp),
            (pc: start + Cast[uint](case.allocation - 1), sp: bp - 8, fp: bp),
            (pc: start + Cast[uint](case.allocation), sp: body_sp, fp: bp),
            (pc: start + 0x70, sp: body_sp, fp: bp),
            (pc: start + 0x80, sp: body_sp - 32, fp: bp),
            // The out-of-line limit slow path has only its small call area below rbp.
            (pc: start + 0x90, sp: bp - 48, fp: bp),
            (pc: rejoin, sp: bp - 48, fp: bp),
            (pc: rejoin + 4, sp: bp - 8, fp: bp),
            (pc: tail, sp: body_sp, fp: bp),
            (pc: tail + 4, sp: bp, fp: bp),
            (pc: tail + 5, sp: bp + 8, fp: caller_bp),
            (pc: detour, sp: body_sp, fp: bp),
            (pc: detour + 4, sp: bp, fp: bp),
            (pc: detour + 5, sp: bp + 8, fp: caller_bp),
        ] {
            if !MitigationTryUnwind(base, state.pc, state.sp, state.fp, 1, bp + 16, caller_bp, caller_pc) {
                passed = false
            }
        }
    }

    // Unwind a JS frame into the entry stub, then through all of the stub's saves to its Mk caller.
    bp := base + 2048
    stub_sp := bp + 16
    caller_bp := base + 3072
    caller_pc := base + 0xC0
    stub_pc := base + MitigationWitnessEntry + 0xB0
    MitigationWitnessStore(base, b"\x01\x1c\x04\x05\x1c\x22\x09\x02\x04\x03\x01\x50", stub_sp + 32, stub_pc)
    MitigationWitnessEntryStore(base, caller_bp, caller_pc)
    if !MitigationTryUnwind(base, base + MitigationWitnessFunction + 0x70, bp - 32, bp, 2, stub_sp + 336, caller_bp, caller_pc) {
        passed = false
    }
    entry := base + MitigationWitnessEntry
    entry_tail := base + MitigationWitnessEntryTail
    for state in [
        (pc: entry, sp: stub_sp + 328, fp: caller_bp),
        (pc: entry + 7, sp: stub_sp, fp: caller_bp),
        (pc: entry + 153, sp: stub_sp, fp: caller_bp),
        (pc: entry_tail, sp: stub_sp, fp: caller_bp),
        (pc: entry_tail + 7, sp: stub_sp + 328, fp: caller_bp),
    ] {
        if !MitigationTryUnwind(base, state.pc, state.sp, state.fp, 1, stub_sp + 336, caller_bp, caller_pc) {
            passed = false
        }
    }
    if DeleteUnwindTable(table) {
        Assert(VmRelease(reservation.addr, MitigationWitnessBytes).ok)
    } else {
        // The isolated process will reclaim the reservation together with an unconfirmed table.
        passed = false
    }
    Assert(passed)
}
