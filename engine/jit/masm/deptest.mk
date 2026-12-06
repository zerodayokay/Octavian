// Why: Realm-dependent compiled code must guard against invalidated assumptions by checking its code object's dependency byte in the current realm before running dependent instructions.
// What: `Frame.DependencyTest`.
// How: Loads `cx.realm` and `realm.deps_base`, compares the `Imm32CodeObject`-relocated dependency byte against `protector.DepValid`, and branches to `dep_slow` otherwise.

import layout
import oct_object.protector
import masm_x64

// Dependency test sequence (`Frame.DependencyTest`):
//     mov   s, [r15 + realm]                    ; the current realm's record
//     mov   s, [s + deps_base]                  ; its dependency table
//     cmp   byte [s + code_index], VALID        ; code_index an Imm32CodeObject disp32
//     jne   dep_slow                            ; out of line: UNVALIDATED validates, INVALID detours or exits
// The Helios default, OSR and resume entries call it after the prologue (s = rax there), and the post-call sequence of
// dependent code after a call with the result live in rax, so the scratch is the caller's.

/// Emits the dependency test of code object `index` (bits 27..0, the `Imm32CodeObject` site's value) with scratch
/// register s: falls through when the byte is `VALID`, else jumps to `dep_slow`. s may not be rsp or a pinned
/// register (`PinnedWrite`); an index past 28 bits is `BadForm`. Clobbers s and the flags. O(1).
export Frame.DependencyTest(&self, code: mut masm_x64.Asm, index: u32, s: Gpr, dep_slow: Label) {
    if !self.Free(code, s) {
        return
    }
    if index > layout.DescriptorIndexMask {
        code.enc.Refuse(Fault.BadForm)
        return
    }
    code.enc.MovRM(Width.W64, s, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxRealm)))
    code.enc.MovRM(Width.W64, s, Mem.Plus(s, Trunc[i32](layout.RealmDepsBase)))
    code.enc.AluMSite(masm_x64.RelocKind.Imm32CodeObject, AluOp.Cmp, Width.W8, s, Trunc[i32](index), i32(protector.DepValid))
    code.enc.Jcc(Cond.Ne, dep_slow)
}
