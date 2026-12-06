// Why: provides a shared disassembly comparison helper for x86-64 selection and
// encoding tests without executing emitted machine bytes.
// What: IselTListing, IselTDisasm, and IselTDisasmMatches.
// How: invokes masm_x64.Disassemble / llvm-objdump and compares normalized instruction
// lines against expected assembly text.

import masm_x64

struct IselTListing {
    found: bool
    lines: List[str]
}

IselTDisasm(sys: &System, code: []u8): IselTListing from sys {
    a := sys.arena
    empty := IselTListing(found: true, lines: List[str].New(a))
    out := masm_x64.Disassemble(sys, code, false) else { return empty }
    if !out.found {
        sys.Print("isel disasm harness: SKIPPED: no llvm-objdump in MK_LLVM's directory or on PATH (L-113)\n") else {}
        return IselTListing(found: false, lines: List[str].New(a))
    }
    got := masm_x64.Instructions(a, out.text) else { return empty }
    return IselTListing(found: true, lines: got)
}

// Disassembles `code` and compares its lines with `want`: true when they match, or when llvm-objdump is missing and optional.
// Prints each line that differs.
IselTDisasmMatches(sys: &System, code: []u8, want: []str): bool {
    listing := IselTDisasm(sys, code)
    if !listing.found {
        return !masm_x64.ObjdumpRequired(sys)
    }
    got := listing.lines.Items()
    var bad := 0
    n := if want.Len() > got.Len() { want.Len() } else { got.Len() }
    for i in 0..n {
        wl := if i < want.Len() { want[i] } else { "<none>" }
        gl := if i < got.Len() { got[i] } else { "<none>" }
        if wl != gl {
            bad += 1
            sys.PrintErr("isel disasm line {i}: want `{wl}`, llvm-objdump `{gl}`\n", (i, wl, gl)) else {}
        }
    }
    sys.Print("isel disasm harness: {n} instructions compared, {b} differ\n", (n: want.Len(), b: bad)) else {}
    return bad == 0
}
