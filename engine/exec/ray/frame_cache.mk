// Why: Ray can leave the dispatcher on every native call. Rebuilding a
// large frame's bytecode on each return makes cost depend on function size.
// What: A run-local cache of immutable verified instructions and constants.
// How: Keep four independent buffers, reusing capacity on eviction. Only
// the original address is published in cx.code. No code-table loan spans
// a native call, and releasing the run arena also releases every buffer.

import oct_front.lumen
import runtime
import std.build

const CodeCacheSlots: int = 4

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

view struct FrameCache {
    entries: [CodeCacheSlots]CodeEntry
    next: int
    recent: int
}

FrameCache.New(a: &Arena): FrameCache from a {
    return FrameCache(entries: [CodeEntry.New(a), CodeEntry.New(a), CodeEntry.New(a), CodeEntry.New(a)], next: 0, recent: 0)
}

/// The caller or most recent native continuation normally hits immediately.
/// Probe all slots so callers and callees with the same low bits coexist.
FrameCache.Find(&self, fn_index: u32): ?int {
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
FrameCache.Prepare(mut self, env: &runtime.Env, fp: u64, fn_index: u32): ?int {
    hit := self.Find(fn_index)
    if build.Profile == build.ProfileKind.Release && hit.IsSome() {
        return hit
    }
    img := runtime.FrameImage(&*env.code, &*env.vs, fp) else {
        return none
    }
    addr := img.Ref().Addr() +% Cast[uint](lumen.ImageCodeOffset)
    if build.Profile != build.ProfileKind.Release {
        CheckFrame(&*env.s.agent_cx, &*env.vs, &*env.code, fp)
        if i := hit {
            if self.entries[i].code_addr == addr {
                return hit
            }
            self.entries[i].valid = false
        }
    }
    bytes := img.Bytes()
    info := lumen.ImageFunction(bytes) else {
        return none
    }
    code := runtime.CodeSectionOf(bytes) else {
        return none
    }
    consts := runtime.RayRt.Consts(bytes)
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
