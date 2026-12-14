// Why: Ray can leave the dispatcher on every native call. Rebuilding a
// large frame's bytecode on each return makes cost depend on function size.
// What: Four copies of immutable verified instructions and constants.
// How: Ordinary calls own their buffers. Async resumptions share buffers
// for one drain only, checking the verified image address on each hit.
// Dispatch reloads the register window from the VM stack at every entry.

import oct_front.lumen
import oct_heap.word
import std.build

const CodeCacheSlots: int = 8

view struct CodeEntry {
    valid: bool
    fn_index: u32
    code_addr: uint
    strict: bool
    code_len: int
    bytes: List[u8]
}

CodeEntry.New(a: &Arena): CodeEntry from a {
    return CodeEntry(valid: false, fn_index: 0, code_addr: 0, strict: false, code_len: 0, bytes: List[u8].New(a))
}

/// A Ray-to-Ray return without decoding the caller a second time.
export struct RayReturn {
    export callee_fp: u64
    export dest_reg: u32
    export next_pc: u32
    export caller_loop_limit: i32
}

const EmptyReturn: RayReturn = RayReturn(callee_fp: 0, dest_reg: 0, next_pc: 0, caller_loop_limit: 256)

/// Dispatch owns all scratch exclusively. The return stack starts empty
/// on every call. RunFrameEnv reloads all addressable registers from the
/// live VM frame before its first instruction, as on a caller transition.
/// No previous register contents are roots or inputs to the next call.
export view struct RayFrameCache {
    export images: RayCodeCache
    export returns: [64]RayReturn
    export regs: [256]u64
}

/// A fresh workspace for one call or an entire non-reentrant drain.
export RayFrameCache.New(a: &Arena, shared: bool): RayFrameCache from a {
    return RayFrameCache(images: RayCodeCache.New(a, shared), returns: [EmptyReturn; 64], regs: [word.Undefined; 256])
}

/// Code copies local to a call or a single drain, never stored in Env.
export view struct RayCodeCache {
    entries: [CodeCacheSlots]CodeEntry
    next: int
    recent: int
    shared: bool
}

/// Shared caches must revalidate an image even in release builds.
RayCodeCache.New(a: &Arena, shared: bool): RayCodeCache from a {
    return RayCodeCache(entries: [
        CodeEntry.New(a), CodeEntry.New(a), CodeEntry.New(a), CodeEntry.New(a),
        CodeEntry.New(a), CodeEntry.New(a), CodeEntry.New(a), CodeEntry.New(a),
    ], next: 0, recent: 0, shared: shared)
}

/// The caller or most recent native continuation normally hits immediately.
/// Probe all slots so callers and callees with the same low bits coexist.
RayCodeCache.Find(&self, fn_index: u32): ?int {
    if self.entries[self.recent].valid && self.entries[self.recent].fn_index == fn_index {
        return some(self.recent)
    }
    for i in 0..CodeCacheSlots {
        if self.entries[i].valid && self.entries[i].fn_index == fn_index {
            return some(i)
        }
    }
    return none
}

/// A verified function image is immutable while its frame is running.
/// Recheck the address and frame contract in checking builds. The caller
/// unwinds on failure, so a partly written slot must never be a cache hit.
RayCodeCache.Prepare(mut self, env: &Env, fp: u64, fn_index: u32): ?int {
    hit := self.Find(fn_index)
    if !self.shared && build.Profile == build.ProfileKind.Release && hit.IsSome() {
        return hit
    }
    img := FrameImage(&*env.code, &*env.vs, fp) else {
        return none
    }
    addr := img.Ref().Addr() +% Cast[uint](lumen.ImageCodeOffset)
    if i := hit {
        if self.entries[i].code_addr == addr { return hit }
        self.entries[i].valid = false
    }
    bytes := img.Bytes()
    info := lumen.ImageFunction(bytes) else {
        return none
    }
    code := CodeSectionOf(bytes) else {
        return none
    }
    consts := RayRt.Consts(bytes)
    slot := self.next
    self.entries[slot].valid = false
    self.entries[slot].bytes.Clear()
    self.entries[slot].bytes.Reserve(code.Len() + consts.Len()) else {
        return none
    }
    self.entries[slot].bytes.Extend(code) else {
        return none
    }
    self.entries[slot].bytes.Extend(consts) else {
        return none
    }
    self.entries[slot].fn_index = fn_index
    self.entries[slot].code_addr = addr
    self.entries[slot].code_len = code.Len()
    self.entries[slot].strict = info.strict
    self.entries[slot].valid = true
    self.next = (slot + 1) % CodeCacheSlots
    return some(slot)
}

// A cache allocation failure falls back to a normal per-run arena.
TryFrameArea(a: &Arena): ?Arena {
    area := a.Sub() else { return none }
    return some(area)
}

/// Dispatch receives only byte copies and the verified image address
/// to publish in the running context. No code-table borrow crosses Ray.
export view struct RayFrameBytes {
    export address: uint
    export strict: bool
    export code: []u8
    export consts: []u8
}

/// Verify and copy a miss before making it available to dispatch.
export RayCodeCache.Load(mut self, env: &Env, fp: u64, fn_index: u32): ?RayFrameBytes from self {
    slot := self.Prepare(env, fp, fn_index) else { return none }
    self.recent = slot
    entry := &self.entries[slot]
    bytes := entry.bytes.Items()
    n := entry.code_len
    return some(RayFrameBytes(address: entry.code_addr, strict: entry.strict, code: bytes[0..n], consts: bytes[n..]))
}
