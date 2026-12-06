// Why: Avoids arena allocation for small, bounded-length vectors until they exceed inline capacity.
// What: `SmallVec[T, N]` with `New`, `Len`, `Cap`, `IsEmpty`, `Push`, `Pop`, `Get`, `GetMut`, `Set`, and `Clear`.
// How: Stores up to `N` elements in a fixed inline array and lazily spills to an arena-backed `List[T]` only on the `(N + 1)`-th push, leaving inline state intact if spill allocation fails.

/// Small inline-buffered vector that stores up to `N` plain elements inline without
/// allocating from the arena, spilling to an arena-backed `List[T]` when full.
export view struct SmallVec[T: Plain, const N: int] {
    inline_buf: [N]?T
    inline_len: int
    spilled: bool
    spill: List[T]
}

/// Constructs an empty `SmallVec[T, N]` backed by `a` on spill. Zero allocations until `Len() > N`.
export SmallVec[T, N].New(a: &Arena): SmallVec[T, N] {
    return SmallVec[T, N](
        inline_buf: [none; N],
        inline_len: 0,
        spilled: false,
        spill: List[T].New(a),
    )
}

/// Returns the number of elements currently stored.
export SmallVec[T, N].Len(&self): int {
    if self.spilled {
        return self.spill.Len()
    }
    return self.inline_len
}

/// Returns the current capacity before the next allocation.
export SmallVec[T, N].Cap(&self): int {
    if self.spilled {
        return self.spill.Len()
    }
    return N
}

/// Returns true iff the vector holds zero elements.
export SmallVec[T, N].IsEmpty(&self): bool {
    return self.Len() == 0
}

/// Appends `x` to the end of the vector, spilling inline elements to the arena if `Len() == N`.
export SmallVec[T, N].Push(mut self, x: T into self): OutOfMemory!void *self into self {
    if self.spilled {
        try self.spill.Push(x)
        return
    }
    if self.inline_len < N {
        self.inline_buf[self.inline_len] = some(x)
        self.inline_len += 1
        return
    }
    self.spill.Clear()
    for i in 0..self.inline_len {
        if item := self.inline_buf[i] {
            self.spill.Push(item) else e {
                self.spill.Clear()
                fail e
            }
        }
    }
    self.spill.Push(x) else e {
        self.spill.Clear()
        fail e
    }
    for i in 0..self.inline_len {
        self.inline_buf[i] = none
    }
    self.inline_len = 0
    self.spilled = true
}

/// Removes and returns the last element, or `none` if empty.
export SmallVec[T, N].Pop(mut self): ?T {
    if self.spilled {
        return self.spill.Pop()
    }
    if self.inline_len == 0 {
        return none
    }
    self.inline_len -= 1
    item := self.inline_buf[self.inline_len]
    self.inline_buf[self.inline_len] = none
    return item
}

/// Returns a shared reference to element `idx`, or `none` if out of bounds.
export SmallVec[T, N].Get(&self, idx: int): ?&T {
    if idx < 0 {
        return none
    }
    if self.spilled {
        if idx >= self.spill.Len() {
            return none
        }
        return some(&self.spill.Items()[idx])
    }
    if idx >= self.inline_len {
        return none
    }
    if item := &self.inline_buf[idx] {
        return some(item)
    }
    return none
}

/// Returns a mutable reference to element `idx`, or `none` if out of bounds.
export SmallVec[T, N].GetMut(mut self, idx: int): ?mut T {
    if idx < 0 {
        return none
    }
    if self.spilled {
        if idx >= self.spill.Len() {
            return none
        }
        return some(mut self.spill.ItemsMut()[idx])
    }
    if idx >= self.inline_len {
        return none
    }
    if item := mut self.inline_buf[idx] {
        return some(item)
    }
    return none
}

/// Replaces element `idx` with `x`; returns `false` if `idx` is out of bounds.
export SmallVec[T, N].Set(mut self, idx: int, x: T into self): bool {
    if idx < 0 {
        return false
    }
    if self.spilled {
        if idx >= self.spill.Len() {
            return false
        }
        self.spill.ItemsMut()[idx] = x
        return true
    }
    if idx >= self.inline_len {
        return false
    }
    self.inline_buf[idx] = some(x)
    return true
}

/// Clears all elements without releasing arena spill capacity.
export SmallVec[T, N].Clear(mut self) {
    if self.spilled {
        self.spill.Clear()
        return
    }
    for i in 0..self.inline_len {
        self.inline_buf[i] = none
    }
    self.inline_len = 0
}
