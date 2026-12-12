// Why: Parse JSON arrays into packed dense element stores without intermediate boxed value churn.
// What: Fast-path JSON array parser supporting packed integer, double, and reference element transitions.
// How: Streams elements into a scratch buffer before committing a single appropriately-typed dense backing store.

import builtins.array
import oct_heap.word
import oct_object.elements
import oct_object.tuning
import runtime

// Fast non-reviver JSON `[...]` array parsing: small arrays (`<= 64` elements) buffer in `val_temps`/`val_buf`, and
// larger arrays collect 64-element nursery chunks (`ArrayFinishChunked`) to allocate ONE exact-capacity final store.

/// Parses a JSON `[...]` array without a reviver: buffers up to 64 elements (`val_temps` + `val_buf` + `ref_mask`) to
/// compute the exact narrowest E5 lattice kind and allocate once; longer arrays collect 64-element nursery chunks via
/// `ArrayFinishChunked` so the final store is allocated ONCE with exact `cap == total_len` (keeping e.g. 2,000-object
/// arrays inside `MediumMaxBytes` nursery instead of spilling to large/old space).
Parser.ArrayFast(mut self, env: mut runtime.Env, depth: u32): word.Value {
    if (depth & 7) == 7 && !HasStackRoom(&*env, NestReserveBytes) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    self.pos += 1
    n := self.buf.Len()
    if self.pos < n && self.buf[self.pos] <= 0x20 {
        self.pos = SkipWsFast(self.buf, self.pos)
    }
    if self.pos >= n {
        return self.Bad(env)
    }
    if self.buf[self.pos] == 0x5D {
        self.pos += 1
        return self.MaterializeArray(env, self.val_sp, 0, 0, elements.KindPackedInt32, 0, self.val_sp)
    }
    if self.val_sp + 3 >= Cast[u64](self.val_buf.Len()) {
        return self.ArrayDeepSlow(env, depth)
    }
    vbase := self.val_sp
    var count: u32 = 0
    var cell_type: u8 = elements.CellInt32
    var ref_mask: u64 = 0
    for {
        v := self.ValueFast(env, depth +% 1)
        if v >= word.Exc {
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            return v
        }
        ct := elements.CellFor(v)
        cell_type = if count == 0 { ct } else { elements.JoinCell(cell_type, ct) }
        self.StoreChild(mut *env.vs, vbase +% u64(count), count, v, mut ref_mask)
        count = count +% 1
        self.val_sp = vbase +% u64(count)
        if self.pos < n && self.buf[self.pos] <= 0x20 {
            self.pos = SkipWsFast(self.buf, self.pos)
        }
        if self.pos >= n {
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            return self.Bad(env)
        }
        next := self.buf[self.pos]
        self.pos += 1
        if next == 0x5D {
            arr_slot := vbase +% u64(count)
            self.val_sp = arr_slot +% 1
            res := self.MaterializeArray(env, vbase, count, count, elements.KindOf(cell_type, false), ref_mask, arr_slot)
            self.val_temps.Store(mut *env.vs, arr_slot, word.Undefined)
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            return res
        }
        if next != 0x2C {
            self.pos -= 1
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            return self.Bad(env)
        }
        if count >= MaxFastArrElems && vbase +% u64(MaxFastArrElems) +% 3 <= Cast[u64](self.val_buf.Len()) {
            // Switch to 64-element nursery chunk collection for exact final capacity at `]`.
            arr_slot := vbase +% u64(count)
            self.val_sp = arr_slot +% 1
            chunk0 := self.MaterializeArray(env, vbase, count, count, elements.KindOf(cell_type, false), ref_mask, arr_slot)
            if chunk0 >= word.Exc {
                self.val_temps.Store(mut *env.vs, arr_slot, word.Undefined)
                self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                return chunk0
            }
            self.val_temps.Store(mut *env.vs, arr_slot, word.Undefined)
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            self.val_temps.Store(mut *env.vs, vbase +% 1, chunk0)
            self.val_sp = vbase +% 2
            chunks := array.NewArray(env, 0)
            if chunks >= word.Exc {
                self.PopValTemps(mut *env.vs, vbase)
                return chunks
            }
            self.val_temps.Store(mut *env.vs, vbase, chunks)
            pushed := array.StoreElement(env, Trunc[u32](self.val_temps.Load(&*env.vs, vbase)), 0, self.val_temps.Load(&*env.vs, vbase +% 1))
            self.val_temps.Store(mut *env.vs, vbase +% 1, word.Undefined)
            self.val_sp = vbase +% 1
            if pushed >= word.Exc {
                self.PopValTemps(mut *env.vs, vbase)
                return pushed
            }
            return self.ArrayFinishChunked(env, vbase, 1, count, cell_type, depth)
        }
        if count >= MaxFastArrElems || self.val_sp + 2 >= Cast[u64](self.val_buf.Len()) {
            arr_slot := vbase +% u64(count)
            self.val_sp = arr_slot +% 1
            cap := if count < 64 { count *% 2 } else { u32(128) }
            arr := self.MaterializeArray(env, vbase, count, cap, elements.KindOf(cell_type, false), ref_mask, arr_slot)
            if arr >= word.Exc {
                self.val_temps.Store(mut *env.vs, arr_slot, word.Undefined)
                self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
                return arr
            }
            self.val_temps.Store(mut *env.vs, arr_slot, word.Undefined)
            self.PopValTempsMasked(mut *env.vs, vbase, ref_mask)
            self.val_temps.Store(mut *env.vs, vbase, arr)
            self.val_sp = vbase +% 1
            return self.ArrayFinishSpilled(env, vbase, count, depth)
        }
    }
}

/// Collects remaining elements of a large array (`> 64` elements) into 64-element nursery chunk arrays rooted in
/// `val_temps[chunks_slot]`, then materializes ONE final exact-capacity array at `]`.
Parser.ArrayFinishChunked(
    mut self,
    env: mut runtime.Env,
    chunks_slot: u64,
    num_chunks0: u32,
    total0: u32,
    cell_type0: u8,
    depth: u32,
): word.Value {
    n := self.buf.Len()
    batch_base := chunks_slot +% 1
    var num_chunks := num_chunks0
    var total := total0
    var global_ct := cell_type0
    var batch_ct: u8 = elements.CellInt32
    var bcount: u32 = 0
    var ref_mask: u64 = 0
    for {
        v := self.ValueFast(env, depth +% 1)
        if v >= word.Exc {
            self.PopValTempsMasked(mut *env.vs, batch_base, ref_mask)
            self.val_temps.Store(mut *env.vs, chunks_slot, word.Undefined)
            self.val_sp = chunks_slot
            return v
        }
        ct := elements.CellFor(v)
        global_ct = elements.JoinCell(global_ct, ct)
        batch_ct = if bcount == 0 { ct } else { elements.JoinCell(batch_ct, ct) }
        self.StoreChild(mut *env.vs, batch_base +% u64(bcount), bcount, v, mut ref_mask)
        bcount = bcount +% 1
        self.val_sp = batch_base +% u64(bcount)
        if self.pos < n && self.buf[self.pos] <= 0x20 {
            self.pos = SkipWsFast(self.buf, self.pos)
        }
        if self.pos >= n {
            self.PopValTempsMasked(mut *env.vs, batch_base, ref_mask)
            self.val_temps.Store(mut *env.vs, chunks_slot, word.Undefined)
            self.val_sp = chunks_slot
            return self.Bad(env)
        }
        next := self.buf[self.pos]
        self.pos += 1
        if next == 0x5D {
            if u64(total) +% u64(bcount) > u64(tuning.ElementsMaxStoreCapacity) {
                self.PopValTempsMasked(mut *env.vs, batch_base, ref_mask)
                self.val_temps.Store(mut *env.vs, chunks_slot, word.Undefined)
                self.val_sp = chunks_slot
                return runtime.InternalIn(env)
            }
            final_len := total +% bcount
            final_slot := batch_base +% u64(bcount)
            self.val_sp = final_slot +% 1
            res := self.MaterializeChunkedArray(
                env,
                chunks_slot,
                num_chunks,
                batch_base,
                bcount,
                final_len,
                elements.KindOf(global_ct, false),
                ref_mask,
                final_slot,
            )
            self.val_temps.Store(mut *env.vs, final_slot, word.Undefined)
            self.PopValTempsMasked(mut *env.vs, batch_base, ref_mask)
            self.val_temps.Store(mut *env.vs, chunks_slot, word.Undefined)
            self.val_sp = chunks_slot
            return res
        }
        if next != 0x2C {
            self.pos -= 1
            self.PopValTempsMasked(mut *env.vs, batch_base, ref_mask)
            self.val_temps.Store(mut *env.vs, chunks_slot, word.Undefined)
            self.val_sp = chunks_slot
            return self.Bad(env)
        }
        if bcount >= MaxFastArrElems {
            chunk_slot := batch_base +% u64(bcount)
            self.val_sp = chunk_slot +% 1
            chunk := self.MaterializeArray(env, batch_base, bcount, bcount, elements.KindOf(batch_ct, false), ref_mask, chunk_slot)
            if chunk >= word.Exc {
                self.val_temps.Store(mut *env.vs, chunk_slot, word.Undefined)
                self.PopValTempsMasked(mut *env.vs, batch_base, ref_mask)
                self.val_temps.Store(mut *env.vs, chunks_slot, word.Undefined)
                self.val_sp = chunks_slot
                return chunk
            }
            self.val_temps.Store(mut *env.vs, chunk_slot, word.Undefined)
            self.PopValTempsMasked(mut *env.vs, batch_base, ref_mask)
            self.val_temps.Store(mut *env.vs, batch_base, chunk)
            self.val_sp = batch_base +% 1
            pushed := array.StoreElement(env, Trunc[u32](self.val_temps.Load(&*env.vs, chunks_slot)), num_chunks, self.val_temps.Load(&*env.vs, batch_base))
            self.val_temps.Store(mut *env.vs, batch_base, word.Undefined)
            self.val_sp = batch_base
            if pushed >= word.Exc {
                self.val_temps.Store(mut *env.vs, chunks_slot, word.Undefined)
                self.val_sp = chunks_slot
                return pushed
            }
            num_chunks = num_chunks +% 1
            total = total +% bcount
            bcount = 0
            ref_mask = 0
            batch_ct = elements.CellInt32
        }
    }
}

/// Finishes a spilled array rooted at `val_temps[arr_slot]` starting from element index `n0`.
Parser.ArrayFinishSpilled(mut self, env: mut runtime.Env, arr_slot: u64, n0: u32, depth: u32): word.Value {
    n := self.buf.Len()
    var k := n0
    for {
        v := self.ValueFast(env, depth +% 1)
        if v >= word.Exc {
            self.PopValTemps(mut *env.vs, arr_slot)
            return v
        }
        val_slot := arr_slot +% 1
        self.val_temps.Store(mut *env.vs, val_slot, v)
        self.val_sp = val_slot +% 1
        r := FastArrayPush(env, &self.val_temps, arr_slot, k, val_slot)
        self.val_temps.Store(mut *env.vs, val_slot, word.Undefined)
        self.val_sp = arr_slot +% 1
        if r >= word.Exc {
            self.PopValTemps(mut *env.vs, arr_slot)
            return r
        }
        k = k +% 1
        if self.pos < n && self.buf[self.pos] <= 0x20 {
            self.pos = SkipWsFast(self.buf, self.pos)
        }
        if self.pos >= n {
            self.PopValTemps(mut *env.vs, arr_slot)
            return self.Bad(env)
        }
        next := self.buf[self.pos]
        self.pos += 1
        if next == 0x5D {
            res := self.val_temps.Load(&*env.vs, arr_slot)
            self.PopValTemps(mut *env.vs, arr_slot)
            return res
        }
        if next != 0x2C {
            self.pos -= 1
            self.PopValTemps(mut *env.vs, arr_slot)
            return self.Bad(env)
        }
    }
}

/// Deep-nesting array fallback when `val_temps` has no room left: reserves 1 temporary on the VM stack.
Parser.ArrayDeepSlow(mut self, env: mut runtime.Env, depth: u32): word.Value {
    t := runtime.Reserve(env, self.fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    arr := array.NewArray(env, 0)
    if arr >= word.Exc {
        return arr
    }
    t.Store(mut *env.vs, 0, arr)
    var k: u32 = 0
    for {
        v := self.ValueFast(env, depth +% 1)
        if v >= word.Exc {
            return v
        }
        r := array.StoreElement(env, Trunc[u32](t.Load(&*env.vs, 0)), k, v)
        if r >= word.Exc {
            return r
        }
        k = k +% 1
        next := self.SkipWs() else {
            return self.Bad(env)
        }
        self.pos += 1
        if next == 0x5D {
            return t.Load(&*env.vs, 0)
        }
        if next != 0x2C {
            self.pos -= 1
            return self.Bad(env)
        }
    }
}
