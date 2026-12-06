// Why: Provides RegExp case-folding canonicalization helpers and inverse pair tables for case-insensitive character-class closure.
// What: `CanonicalizeUnicode`, `CanonicalizeLegacy`, `FoldPairs`, and `UpperKeys`.
// How: Delegates `u`/`v`-mode folding to `SimpleCaseFold`, enforces single-code-unit and non-ASCII-to-ASCII guards in `CanonicalizeLegacy`, and exposes sorted key/value slices from `tables.mk`.

/// ECMA-262 22.2.2.7.3 Canonicalize(rer, ch) with `u` or `v` and `i`: simple case folding (CaseFolding.txt, C and S).
// ECMA-262 22.2.2.7.3 Canonicalize (sec-runtime-semantics-canonicalize-ch)
export CanonicalizeUnicode(cp: u32): u32 {
    // 1. If HasEitherUnicodeFlag(rer) is true and rer.[[IgnoreCase]] is true, then a. If the file CaseFolding.txt
    // provides a simple or common case folding mapping for ch, return the result of applying that mapping to ch.
    // b. Return ch.
    return SimpleCaseFold(cp)
}

/// ECMA-262 22.2.2.7.3 Canonicalize(rer, ch) with `i` and neither `u` nor `v`, for code unit `cu`: the full uppercase
/// mapping when it is one code unit and does not take a non-ASCII unit to an ASCII one.
// ECMA-262 22.2.2.7.3 Canonicalize (sec-runtime-semantics-canonicalize-ch)
export CanonicalizeLegacy(cu: u32): u32 {
    // 3. Let cp be the code point whose numeric value is the numeric value of ch. 4. Let u be toUppercase(« cp »),
    // according to the Unicode Default Case Conversion algorithm (UnicodeData.txt and SpecialCasing.txt's
    // unconditional mappings). 5. Let uStr be CodePointsToString(u).
    packed := LookupPackedMap(UpperMapKeys[..], UpperMapVals[..], cu)
    if packed == 0 {
        return cu
    }
    // 6. If the length of uStr != 1, return ch: a second scalar sits above bit 21, and one scalar above U+FFFF is two
    // code units, so either is above 0xFFFF.
    if packed > 0xFFFF {
        return cu
    }
    cu2 := Trunc[u32](packed)
    // 8. If the numeric value of ch >= 128 and the numeric value of cu < 128, return ch. 9. Return cu.
    if cu >= 128 && cu2 < 128 {
        return cu
    }
    return cu2
}

/// The code points simple case folding changes, sorted, and what each folds to (`CanonicalizeUnicode`'s pairs).
export FoldPairs(): (keys: []u32, vals: []u32) {
    return (keys: (&CaseFoldKeys)[..], vals: (&CaseFoldVals)[..])
}

/// The code points that may have a full uppercase mapping, sorted: `CanonicalizeLegacy` changes only these.
export UpperKeys(): []u32 {
    return (&UpperMapKeys)[..]
}
