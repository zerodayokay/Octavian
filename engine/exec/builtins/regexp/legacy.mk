// Why: constructor accessors are observable across realms and receiver changes.
// What: RegExp.input, captured strings, left/right context and their aliases.
// How: validate the intrinsic receiver before coercion. Read the last subject
// through its generation-checked root and slice the requested UTF-16 range.
// See https://github.com/tc39/proposal-regexp-legacy-features

import oct_heap.word
import oct_object.realm
import regex
import runtime

const LeftContext: int = realm.LastCapture + 1
const RightContext: int = LeftContext + 1

LegacyTypeError(env: mut runtime.Env): word.Value {
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Invalid legacy RegExp accessor")
}

ValidReceiver(env: &runtime.Env, fp: u64): bool {
    return runtime.ThisArg(env, fp) == env.realm.GetIntrinsic(realm.IntrinsicId.RegExp)
}

GetInput(env: mut runtime.Env, fp: u64): word.Value {
    if !ValidReceiver(&*env, fp) {
        return LegacyTypeError(env)
    }
    history := env.realm.MatchHistory()
    if history.input != 0 {
        return runtime.GetPinnedJobRootGen(&*env, history.input)
    }
    if history.invalid {
        return LegacyTypeError(env)
    }
    if history.subject == 0 {
        return word.EncodeStringUnchecked(env.names.empty)
    }
    return runtime.GetPinnedJobRootGen(&*env, history.subject)
}

SetInput(env: mut runtime.Env, fp: u64): word.Value {
    if !ValidReceiver(&*env, fp) {
        return LegacyTypeError(env)
    }
    value := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(value) {
        return value
    }
    var pins := runtime.PinWriter(jobs: mut *env.jobs, bt: &*env.s.bt, rem: mut *env.trusted_rem)
    pin := pins.Hold(env.realm.MatchHistory().input, value) else {
        return runtime.InternalIn(env)
    }
    env.realm.MatchHistoryMut().input = pin
    return word.Undefined
}

Capture(env: mut runtime.Env, fp: u64, which: int): word.Value {
    if !ValidReceiver(&*env, fp) || env.realm.MatchHistory().invalid {
        return LegacyTypeError(env)
    }
    history := env.realm.MatchHistory()
    empty := word.EncodeStringUnchecked(env.names.empty)
    if history.subject == 0 || (which <= realm.LegacyCaptureCount && which > history.groups) ||
        (which == realm.LastCapture && history.groups == 0) {
        return empty
    }
    subject := runtime.GetPinnedJobRootGen(&*env, history.subject)
    if !word.IsString(subject) {
        return runtime.InternalIn(env)
    }
    var start: u64 = 0
    var end: u64 = 0
    if which == LeftContext {
        end = u64(history.bounds[0])
    } else if which == RightContext {
        start = u64(history.bounds[1])
        end = u64(env.s.Cells().Units(word.RefIndex(subject)))
    } else {
        start = u64(history.bounds[which * 2])
        end = u64(history.bounds[which * 2 + 1])
    }
    if start == u64(regex.NoPos) || end <= start {
        return empty
    }
    idx := env.s.Substring(word.RefIndex(subject), start, end) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeStringUnchecked(idx)
}

/// Legacy RegExp getter for `input`.
export LegacyInput(env: mut runtime.Env, fp: u64): word.Value {
    return GetInput(env, fp)
}

/// Legacy RegExp getter for `$_`.
export LegacyInputAlias(env: mut runtime.Env, fp: u64): word.Value {
    return GetInput(env, fp)
}

/// Legacy RegExp setter for `input`.
export LegacySetInput(env: mut runtime.Env, fp: u64): word.Value {
    return SetInput(env, fp)
}

/// Legacy RegExp setter for `$_`.
export LegacySetInputAlias(env: mut runtime.Env, fp: u64): word.Value {
    return SetInput(env, fp)
}

/// Legacy RegExp getter for `lastMatch`.
export LegacyMatch(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, 0)
}

/// Legacy RegExp getter for `$&`.
export LegacyWhole(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, 0)
}

/// Legacy RegExp getter for `lastParen`.
export LegacyLast(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, realm.LastCapture)
}

/// Legacy RegExp getter for `$+`.
export LegacyLastAlias(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, realm.LastCapture)
}

/// Legacy RegExp getter for `leftContext`.
export LegacyLeft(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, LeftContext)
}

/// Legacy RegExp getter for `$\``.
export LegacyBefore(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, LeftContext)
}

/// Legacy RegExp getter for `rightContext`.
export LegacyRight(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, RightContext)
}

/// Legacy RegExp getter for `$'`.
export LegacyAfter(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, RightContext)
}

/// Legacy RegExp getter for `$1`.
export LegacyGroup1(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, 1)
}

/// Legacy RegExp getter for `$2`.
export LegacyGroup2(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, 2)
}

/// Legacy RegExp getter for `$3`.
export LegacyGroup3(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, 3)
}

/// Legacy RegExp getter for `$4`.
export LegacyGroup4(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, 4)
}

/// Legacy RegExp getter for `$5`.
export LegacyGroup5(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, 5)
}

/// Legacy RegExp getter for `$6`.
export LegacyGroup6(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, 6)
}

/// Legacy RegExp getter for `$7`.
export LegacyGroup7(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, 7)
}

/// Legacy RegExp getter for `$8`.
export LegacyGroup8(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, 8)
}

/// Legacy RegExp getter for `$9`.
export LegacyGroup9(env: mut runtime.Env, fp: u64): word.Value {
    return Capture(env, fp, 9)
}
