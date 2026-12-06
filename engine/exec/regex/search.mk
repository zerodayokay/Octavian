// Why: Implements SIMD-accelerated window prefilters for required bytes and literal prefixes across both regex engines.
// What: `ScanWindow` and internal `ScanStep`, `ScanState`, `StartCursor`, `PrefixScan`, `PrefixWindow`, and `ByteWindow`.
// How: Scans in 65,536-byte chunks via `std.simd` and counts one engine step per window so even massive subjects obey the 4,096-step interrupt poll bound.

import oct_object.string
import std.simd

/// The bytes one prefilter step scans.
export const ScanWindow: int = 65536

/// What one window of a scan found.
enum ScanStep {
    /// The scan ended here (`ScanState.at` and `units` say where).
    Found
    /// Nothing in the rest of the subject.
    Gone
    /// Nothing in this window: the next one starts at `ScanState.at`.
    More
}

/// A scan in progress: the next window's first byte, and the UTF-16 units skipped since the scan began.
struct ScanState {
    at: int
    units: u64
}

/// Where a search from UTF-16 index `unit` at position `from` starts: with `u` or `v`, a position inside a pair is
/// that pair's code point (22.2.7.2 RegExpBuiltinExec's inputIndex), one unit back. The engines report captures
/// from there; RegExpBuiltinExec's match index is its lastIndex.
StartCursor(from: string.Pos, unit: u64, unicode: bool): Cursor {
    if unicode && from.odd && unit > 0 {
        return Cursor(byte: from.byte, unit: unit - 1, odd: false)
    }
    return Cursor(byte: from.byte, unit: unit, odd: from.odd)
}

/// The scan for `needle` starting at cursor `c`, which never starts at a pair's low half: from an odd cursor the
/// search starts after the pair, one unit on.
PrefixScan(c: Cursor): ScanState {
    if c.odd {
        return ScanState(at: Cast[int](c.byte) + 4, units: 1)
    }
    return ScanState(at: Cast[int](c.byte), units: 0)
}

/// One window of the search for `needle` (not empty) in `b`: on `Found`, `s.at` is the match's byte and `s.units`
/// counts the units skipped to it.
ScanState.PrefixWindow(mut self, b: []u8, needle: []u8): ScanStep {
    from := self.at
    if from + needle.Len() > b.Len() {
        return ScanStep.Gone
    }
    // A match starting in this window may end past it.
    end := if from + ScanWindow + needle.Len() - 1 < b.Len() { from + ScanWindow + needle.Len() - 1 } else { b.Len() }
    if at := string.FindBytes(b[..end], needle, from) {
        self.units += Cast[u64](simd.Utf16LenBytes(b[from..at]))
        self.at = at
        return ScanStep.Found
    }
    next := from + ScanWindow
    if next >= b.Len() {
        return ScanStep.Gone
    }
    // simd.Utf16LenBytes counts the bytes that are not continuation bytes, so window counts add up across a split
    // sequence.
    self.units += Cast[u64](simd.Utf16LenBytes(b[from..next]))
    self.at = next
    return ScanStep.More
}

/// One window of the search for byte `r` from `s.at`: `Found` when the window holds it.
ScanState.ByteWindow(mut self, b: []u8, r: u8): ScanStep {
    from := self.at
    if from >= b.Len() {
        return ScanStep.Gone
    }
    end := if from + ScanWindow < b.Len() { from + ScanWindow } else { b.Len() }
    if simd.IndexByte(b[from..end], r).IsSome() {
        return ScanStep.Found
    }
    if end == b.Len() {
        return ScanStep.Gone
    }
    self.at = end
    return ScanStep.More
}
