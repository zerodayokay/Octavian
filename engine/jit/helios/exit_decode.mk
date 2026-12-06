// Why: Validates and decodes serialized deoptimization exit descriptors from a compiled code object's `exits` stream without allocating.
// What: `ExitTable` (`Open`, `Count`, `Bytes`, `Descriptor`, `Frames`, `Objects`), `ExitDesc` (`Kind`), `ExitDescFrame`, `ExitFrames` (`Next`, `Recipe`), `ExitDescObject`, and `ExitObjects` (`Next`, `Field`).
// How: Validates descriptor spans, canonical LEB128 varints, delta bases, recipe constraints, and frame/pending-register invariants linearly up front so runtime exit cursors never panic on malformed input.

import helios_ir

/// A code object's `exits` stream: the descriptor offset table and the descriptors (exit_format.mk).
export view struct ExitTable {
    bytes: []u8
    count: int
}

/// The stream over `bytes`, or none for an invalid table header. Descriptors check their own spans lazily.
export ExitTable.Open(bytes: []u8): ?ExitTable {
    n := ExitU32At(bytes, 0) else { return none }
    first := 4 + 4 * int(n)
    if first > bytes.Len() || bytes.Len() > 0xFFFF_FFFF {
        return none
    }
    if n == 0 {
        if bytes.Len() != first {
            return none
        }
    } else {
        at := ExitU32At(bytes, 4) else { return none }
        if int(at) != first || first == bytes.Len() {
            return none
        }
    }
    return some(ExitTable(bytes: bytes, count: int(n)))
}

/// The number of descriptors.
export ExitTable.Count(&self): int {
    return self.count
}

/// The bytes of the stream.
export ExitTable.Bytes(&self): []u8 from self {
    return self.bytes
}

/// One descriptor's header (see exit_format.mk). Read the frames and objects with the table's cursors.
export struct ExitDesc {
    /// The ledger kind byte: a `CheckKind` tag, or `ExitNoKind` (see `Kind`).
    export kind: u8
    /// The ledger site (code record, bytecode offset); (0, 0) when `kind` is `ExitNoKind`.
    export site: helios_ir.Site
    /// The frame count (at least 1), outermost first.
    export nframes: u32
    /// The `Remat` object count, for the shim's `Roots` scope.
    export nobjects: u32
    /// The field recipe count over all objects.
    export nfields: u32
    /// True for a lazy exit with a pending call result: `result` says where the result is.
    export has_result: bool
    /// The call result's recipe when `has_result`.
    export result: helios_ir.Recipe
    // True when the descriptor carries its site (ExitFlagSite); the first own frame header, the base's first frame
    // header (or -1 for a full descriptor), the delta's first differing recipe (its count) and the object table.
    own_site: bool
    frames: int
    end: int
    base_frames: int
    base_end: int
    diffs: int
    objects: int
}

/// The ledger kind to OR into the site's ledger word, or none for an exit that records nothing (a lazy exit, a
/// poll's exit). A `TierUp` exit records nothing either; the shim tests for it.
export ExitDesc.Kind(&self): ?helios_ir.CheckKind {
    if int(self.kind) >= helios_ir.CheckKindCount {
        return none
    }
    return some(Cast[helios_ir.CheckKind](self.kind))
}

/// Descriptor `i`, validated, or none when `i` is out of range or its bytes are malformed. O(its bytes and its
/// base's).
export ExitTable.Descriptor(&self, i: int): ?ExitDesc {
    var d := self.Head(i, true) else { return none }
    if d.base_frames >= 0 {
        if !self.CheckDelta(i, mut d) {
            return none
        }
    }
    if !self.CheckWalk(mut d) {
        return none
    }
    return some(d)
}

// The header of descriptor `i`, unvalidated past itself: its fields, and the positions of its parts.
ExitTable.Head(&self, i: int, allow_delta: bool): ?ExitDesc {
    if i < 0 || i >= self.count {
        return none
    }
    b := self.bytes
    start := 4 + 4 * self.count
    at := ExitU32At(b, 4 + 4 * i) else { return none }
    if int(at) < start {
        return none
    }
    if i > 0 {
        prev := ExitU32At(b, 4 * i) else { return none }
        if int(prev) < start || prev >= at {
            return none
        }
    }
    var end := b.Len()
    if i + 1 < self.count {
        next := ExitU32At(b, 4 + 4 * (i + 1)) else { return none }
        end = int(next)
    }
    if int(at) >= end || end > b.Len() {
        return none
    }
    var r := ExitReaderAt(int(at), end, b.Len())
    flags := r.Byte(b)
    kind := r.Byte(b)
    own_site := (flags & ExitFlagSite) != 0
    if (flags & ~(ExitFlagBase | ExitFlagResult | ExitFlagSite)) != 0 || (kind != ExitNoKind && int(kind) >= helios_ir.CheckKindCount) || (own_site && kind == ExitNoKind) {
        return none
    }
    // Without its own site, a check's site is its innermost frame's, which `CheckWalk` fills in.
    var site := helios_ir.Site(code: 0, offset: 0)
    if own_site {
        site.code = r.Varint(b)
        site.offset = r.Varint(b)
    }
    var base := -1
    var nobjects: u32 = 0
    var nfields: u32 = 0
    if (flags & ExitFlagBase) != 0 {
        if !allow_delta {
            return none
        }
        base = int(r.Varint(b))
    } else {
        nobjects = r.Varint(b)
        nfields = r.Varint(b)
    }
    nframes := r.Varint(b)
    has_result := (flags & ExitFlagResult) != 0
    if has_result && kind != ExitNoKind {
        return none
    }
    var result := helios_ir.Recipe(tag: helios_ir.RecipeTag.Undefined, reg: 0, kind: helios_ir.TagKind.Object, at: 0)
    if has_result {
        result = r.Recipe(b, nobjects, ExitPlace.Result)
    }
    if r.bad || nframes == 0 || int(nframes) > (end - r.pos) / 4 {
        return none
    }
    frames := r.pos
    var diffs := -1
    if base >= 0 {
        // A delta's frame headers carry no recipes: its differing recipes follow the last one.
        for _ in 0..int(nframes) {
            for _ in 0..4 {
                _ = r.Varint(b)
            }
            if r.bad {
                return none
            }
        }
        diffs = r.pos
    }
    return some(ExitDesc(kind: kind, site: site, nframes: nframes, nobjects: nobjects, nfields: nfields, has_result: has_result, result: result, own_site: own_site, frames: frames, end: end, base_frames: base, base_end: 0, diffs: diffs, objects: -1))
}

// Checks a delta's base (a full descriptor of a lower index, with no objects and the same frame count) and points
// `d.base_frames` at its first frame header. `d.base_frames` holds the base index on entry.
ExitTable.CheckDelta(&self, i: int, d: mut ExitDesc): bool {
    bi := d.base_frames
    if bi >= i {
        return false
    }
    var base := self.Head(bi, false) else { return false }
    if base.nobjects != 0 || base.nfields != 0 || base.nframes != d.nframes || !self.CheckWalk(mut base) {
        return false
    }
    d.base_frames = base.frames
    d.base_end = base.end
    return true
}

// Walks every frame and recipe, then the object table, checking the counts and that the innermost frame has a
// pending register exactly when the descriptor has a result; sets `d.objects`, and a check's site when it is
// the innermost frame's.
ExitTable.CheckWalk(&self, d: mut ExitDesc): bool {
    var fc := self.Frames(&*d)
    var n: u32 = 0
    var kept_cell := false
    var all_keep := true
    var inner := ExitDescFrame(code: 0, offset: 0, pending: helios_ir.NoReg, nregs: 0)
    for {
        fr := fc.Next() else { break }
        n += 1
        inner = fr
        var k := 0
        for {
            r := fc.Recipe() else { break }
            if r.tag == helios_ir.RecipeTag.Keep {
                kept_cell = kept_cell || k != helios_ir.FsArgc
            } else {
                all_keep = false
            }
            k += 1
        }
    }
    if fc.r.bad || fc.base.bad || fc.diff.bad || n != d.nframes || fc.left_diffs != 0 || fc.next_diff != ExitNoDiff {
        return false
    }
    if d.has_result != (inner.pending != helios_ir.NoReg) || !ExitKeepFits(kept_cell, all_keep, d.nframes, d.has_result) || (kept_cell && d.nobjects != 0) {
        return false
    }
    if d.kind != ExitNoKind {
        if !d.own_site {
            d.site = helios_ir.Site(code: inner.code, offset: inner.offset)
        } else if d.site.code == inner.code && d.site.offset == inner.offset {
            return false
        }
    }
    if d.base_frames >= 0 {
        return fc.r.pos == d.diffs && fc.diff.pos == d.end && fc.base.pos == d.base_end
    }
    d.objects = fc.r.pos
    var oc := self.Objects(&*d)
    var no: u32 = 0
    var nf: u32 = 0
    for oc.Next().IsSome() {
        no += 1
        for oc.Field().IsSome() {
            nf += 1
        }
    }
    return !oc.r.bad && oc.r.pos == d.end && no == d.nobjects && nf == d.nfields
}

/// One frame of a descriptor: the code record (its index in the code object's inlined-code table), the bytecode
/// offset to resume at, the pending call result's Lumen register (`helios_ir.NoReg` for none), and the register
/// count excluding r0 (`this`). The frame has `helios_ir.FsRegs + nregs` recipes.
export struct ExitDescFrame {
    export code: u32
    export offset: u32
    export pending: u32
    export nregs: u32
}

// No further differing recipe.
const ExitNoDiff: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// A cursor over a descriptor's frames and their recipes: `Next` moves to the next frame (skipping what is left of
/// the current one), `Recipe` yields the current frame's next recipe.
export view struct ExitFrames {
    b: []u8
    // The own frame headers (and, in a full descriptor, their recipes).
    r: ExitReader
    // A delta's base frames, and its differing recipes.
    base: ExitReader
    diff: ExitReader
    delta: bool
    nobjects: u32
    left_frames: u32
    left_recipes: u32
    flat: u64
    argc_at: u64
    pending_at: u64
    next_diff: u64
    left_diffs: u32
}

/// The frame cursor of descriptor `d` (from `Descriptor`).
export ExitTable.Frames(&self, d: &ExitDesc): ExitFrames from self {
    b := self.bytes
    delta := d.base_frames >= 0
    var diff := ExitReaderAt(if delta { d.diffs } else { 0 }, d.end, b.Len())
    var left_diffs: u32 = 0
    var next_diff := ExitNoDiff
    if delta {
        left_diffs = diff.Varint(b)
        if left_diffs > 0 {
            left_diffs -= 1
            next_diff = u64(diff.Varint(b))
        }
    }
    return ExitFrames(
        b: b,
        r: ExitReaderAt(d.frames, if delta { d.diffs } else { d.end }, b.Len()),
        base: ExitReaderAt(if delta { d.base_frames } else { 0 }, d.base_end, b.Len()),
        diff: diff,
        delta: delta,
        nobjects: d.nobjects,
        left_frames: d.nframes,
        left_recipes: 0,
        flat: 0,
        argc_at: 0,
        pending_at: ExitNoDiff,
        next_diff: next_diff,
        left_diffs: left_diffs,
    )
}

/// The next frame, outermost first, or none after the last or on malformed bytes.
export ExitFrames.Next(mut self): ?ExitDescFrame {
    for self.left_recipes > 0 {
        if self.Recipe().IsNone() {
            return none
        }
    }
    if self.left_frames == 0 {
        return none
    }
    self.left_frames -= 1
    b := self.b
    code := self.r.Varint(b)
    offset := self.r.Varint(b)
    p := self.r.Varint(b)
    nregs := self.r.Varint(b)
    pending := if p == 0 { helios_ir.NoReg } else { p - 1 }
    if self.delta {
        // The base's frame header: only its register count must agree (its recipes are read below).
        for _ in 0..3 {
            _ = self.base.Varint(b)
        }
        if self.base.Varint(b) != nregs {
            self.base.bad = true
        }
    }
    // The pending register is one of the frame's: the shim writes the frame's pending result to its cell.
    if self.r.bad || self.base.bad || u64(nregs) + 4 > u64(0xFFFF_FFFF) || (pending != helios_ir.NoReg && (pending == 0 || pending > nregs)) {
        self.r.bad = true
        self.left_frames = 0
        return none
    }
    self.left_recipes = nregs + 4
    self.argc_at = self.flat + u64(helios_ir.FsArgc)
    self.pending_at = if pending != helios_ir.NoReg { self.flat + u64(helios_ir.FsThis) + u64(pending) } else { ExitNoDiff }
    return some(ExitDescFrame(code: code, offset: offset, pending: pending, nregs: nregs))
}

/// The current frame's next recipe, or none at its end or on malformed bytes.
export ExitFrames.Recipe(mut self): ?helios_ir.Recipe {
    if self.left_recipes == 0 {
        return none
    }
    b := self.b
    place := if self.flat != self.argc_at { ExitPlace.Cell } else if self.flat == u64(helios_ir.FsArgc) { ExitPlace.OuterArgc } else { ExitPlace.InlinedArgc }
    if !self.delta {
        x := self.r.Recipe(b, self.nobjects, place)
        return self.Yield(x, self.r.bad)
    }
    var x := self.base.Recipe(b, 0, place)
    if self.flat == self.next_diff {
        replacement := self.diff.Recipe(b, 0, place)
        if ExitSameRecipe(x, replacement) {
            self.diff.bad = true
        }
        x = replacement
        self.next_diff = ExitNoDiff
        if self.left_diffs > 0 {
            self.left_diffs -= 1
            self.next_diff = self.flat + 1 + u64(self.diff.Varint(b))
        }
    }
    return self.Yield(x, self.base.bad || self.diff.bad)
}

// Counts recipe `x` read, or ends the cursor when the read failed.
ExitFrames.Yield(mut self, x: helios_ir.Recipe, bad: bool): ?helios_ir.Recipe {
    if bad || (self.flat == self.pending_at && x.tag != helios_ir.RecipeTag.Undefined) {
        self.r.bad = true
        self.left_recipes = 0
        self.left_frames = 0
        return none
    }
    self.left_recipes -= 1
    self.flat += 1
    return some(x)
}

/// One `Remat` object of a descriptor's table: the shape id to allocate it with and its field count.
export struct ExitDescObject {
    export shape: u32
    export nfields: u32
}

/// A cursor over a descriptor's `Remat` objects, in id order, and their field recipes.
export view struct ExitObjects {
    b: []u8
    r: ExitReader
    nobjects: u32
    left_objects: u32
    left_fields: u32
}

/// The object cursor of descriptor `d` (from `Descriptor`): empty for a delta, which has no objects.
export ExitTable.Objects(&self, d: &ExitDesc): ExitObjects from self {
    b := self.bytes
    left := if d.objects >= 0 { d.nobjects } else { 0 }
    return ExitObjects(b: b, r: ExitReaderAt(if d.objects >= 0 { d.objects } else { 0 }, d.end, b.Len()), nobjects: d.nobjects, left_objects: left, left_fields: 0)
}

/// The next object, or none after the last or on malformed bytes.
export ExitObjects.Next(mut self): ?ExitDescObject {
    for self.left_fields > 0 {
        if self.Field().IsNone() {
            return none
        }
    }
    if self.left_objects == 0 {
        return none
    }
    self.left_objects -= 1
    shape := self.r.Varint(self.b)
    nfields := self.r.Varint(self.b)
    if self.r.bad {
        self.left_objects = 0
        return none
    }
    self.left_fields = nfields
    return some(ExitDescObject(shape: shape, nfields: nfields))
}

/// The current object's next field recipe (a `Remat` field names another object of the table), or none at its end.
export ExitObjects.Field(mut self): ?helios_ir.Recipe {
    if self.left_fields == 0 {
        return none
    }
    x := self.r.Recipe(self.b, self.nobjects, ExitPlace.Field)
    if self.r.bad {
        self.left_fields = 0
        self.left_objects = 0
        return none
    }
    self.left_fields -= 1
    return some(x)
}
