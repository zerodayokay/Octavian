// Why: Symbol constructor, global registry operations, and Symbol.prototype methods create, look up, and describe symbols.
//
// What: SymbolConstructor, SymbolConstructorNative, SymbolFor, SymbolForNative, KeyFor, ThisSymbolValue, Description, SymbolToString, DescriptiveString, KeyForNative, DescriptionNative, ToStringNative, and ValueOfNative.
//
// How: Roots description and intermediate strings on Env.root_scope across allocations, with a safe non-moving fallback when root_scope is absent in unit tests.

import builtins.object
import oct_heap.halo
import oct_heap.word
import oct_object.cell
import oct_object.symbol
import runtime
import stdrt = std.runtime

/// Linear handle rooting a JS `word.Value` on `env.root_scope` when installed (always true in engine runs).
linear mut view struct SymRoot {
    root: ?stdrt.Root[word.Value]
    fallback: word.Value
}

SymRoot.Push(rs_opt: ?&stdrt.RootScope, v: word.Value): SymRoot from rs_opt {
    if rs := rs_opt {
        return SymRoot(root: some(rs.Push(v)), fallback: word.Undefined)
    }
    return SymRoot(root: none, fallback: v)
}

SymRoot.Get(&self): word.Value {
    if r := &self.root {
        return r.Get()
    }
    return self.fallback
}

SymRoot.Set(mut self, v: word.Value) {
    if r := &self.root {
        r.Set(v)
        return
    }
    self.fallback = v
}

SymRoot.Pop(self) {
    SymRoot(root: opt, fallback: _) := self
    if r := opt {
        r.Pop()
    }
}

// ECMA-262 20.4.1.1 Symbol (sec-symbol-description)
/// A new Symbol described by ToString(`description`) (none when undefined), or a sentinel.
export SymbolConstructor(env: mut runtime.Env, pinned: mut halo.PinnedSymbolAllocator, hasher: &cell.AgentHashGen, new_target: word.Value, description: word.Value): word.Value {
    // 1. If NewTarget is not undefined, throw a TypeError exception.
    if !word.IsUndefined(new_target) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Symbol is not a constructor")
    }
    // 2. If description is undefined, let descString be undefined. 3. Else, let descString be ? ToString(description).
    var r_desc := SymRoot.Push(env.root_scope, word.Undefined)
    defer r_desc.Pop()
    if !word.IsUndefined(description) {
        desc := runtime.ToString(env, description)
        if word.IsSentinel(desc) {
            return desc
        }
        r_desc.Set(desc)
    }
    // 4. Return a new Symbol whose [[Description]] is descString (allocated old and pinned).
    sym := symbol.NewSymbol(mut *env.s, pinned, hasher, r_desc.Get()) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeSymbolUnchecked(sym)
}

// ECMA-262 20.4.1.1 Symbol (sec-symbol-description)
/// The native of `Symbol([description])` backed by `env.pinned_syms` and `env.hash_gen`.
export SymbolConstructorNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If NewTarget is not undefined, throw a TypeError exception.
    if !word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Symbol is not a constructor")
    }
    // 2-3. Coerce description when not undefined, rooting across symbol allocation.
    var r_desc := SymRoot.Push(env.root_scope, word.Undefined)
    defer r_desc.Pop()
    arg0 := runtime.Arg(&*env, fp, 0)
    if !word.IsUndefined(arg0) {
        desc := runtime.ToString(env, arg0)
        if word.IsSentinel(desc) {
            return desc
        }
        r_desc.Set(desc)
    }
    hasher := env.hash_gen else {
        return runtime.InternalIn(env)
    }
    if pinned := mut env.pinned_syms {
        sym := symbol.NewSymbol(mut *env.s, mut **pinned, hasher, r_desc.Get()) else {
            return runtime.InternalIn(env)
        }
        return word.EncodeSymbolUnchecked(sym)
    }
    return runtime.InternalIn(env)
}

// ECMA-262 20.4.2.4 Symbol.for (sec-symbol.for)
/// The registered Symbol of ToString(`key`), registered now when it was not, or a sentinel.
export SymbolFor(env: mut runtime.Env, registry: &symbol.SymbolRegistry, hasher: &cell.AgentHashGen, key: word.Value): word.Value {
    // 1. Let stringKey be ? ToString(key).
    s := runtime.ToString(env, key)
    if word.IsSentinel(s) {
        return s
    }
    r_s := SymRoot.Push(env.root_scope, s)
    defer r_s.Pop()
    // 2-6. The registry's lookup and registration (oct_object.symbol).
    sym := symbol.SymbolFor(mut *env.s, env.atoms, registry, hasher, word.RefIndex(r_s.Get())) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeSymbolUnchecked(sym)
}

// ECMA-262 20.4.2.4 Symbol.for (sec-symbol.for)
/// The native of `Symbol.for(key)` backed by `env.symbol_reg` and `env.hash_gen`.
export SymbolForNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let stringKey be ? ToString(key).
    s := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(s) {
        return s
    }
    r_s := SymRoot.Push(env.root_scope, s)
    defer r_s.Pop()
    registry := env.symbol_reg else {
        return runtime.InternalIn(env)
    }
    hasher := env.hash_gen else {
        return runtime.InternalIn(env)
    }
    sym := symbol.SymbolFor(mut *env.s, env.atoms, registry, hasher, word.RefIndex(r_s.Get())) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeSymbolUnchecked(sym)
}

// ECMA-262 20.4.2.8 Symbol.keyFor (sec-symbol.keyfor)
/// The registry key of `sym`, undefined, or a sentinel (a TypeError for a non-Symbol).
export KeyFor(env: mut runtime.Env, sym: word.Value): word.Value {
    // 1. If sym is not a Symbol, throw a TypeError exception.
    if !word.IsSymbol(sym) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Symbol.keyFor: argument is not a symbol")
    }
    // 2. Return KeyForSymbol(sym).
    return symbol.KeyForSymbol(env.s.Cells(), word.RefIndex(sym))
}

// ECMA-262 20.4.3.4.1 ThisSymbolValue (sec-thissymbolvalue)
/// The Symbol `v` is or wraps, or a sentinel (a TypeError).
export ThisSymbolValue(env: mut runtime.Env, v: word.Value): word.Value {
    // 1. If value is a Symbol, return value.
    if word.IsSymbol(v) {
        return v
    }
    // 2. If value is an Object and value has a [[SymbolData]] internal slot, then a. Let s be value.[[SymbolData]].
    // b. Assert: s is a Symbol. c. Return s.
    if word.IsObject(v) {
        if d := object.PrimitiveData(env, word.RefIndex(v), cell.InstanceSymbolWrapper) {
            if word.IsSymbol(d) {
                return d
            }
        }
    }
    // 3. Throw a TypeError exception.
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Symbol.prototype method called on an incompatible receiver")
}

// ECMA-262 20.4.3.2 get Symbol.prototype.description (sec-symbol.prototype.description)
/// this's Symbol's [[Description]] (a String or undefined), or a sentinel.
export Description(env: mut runtime.Env, this: word.Value): word.Value {
    // 1. Let s be the this value. 2. Let sym be ? ThisSymbolValue(s). 3. Return sym.[[Description]].
    sym := ThisSymbolValue(env, this)
    if word.IsSentinel(sym) {
        return sym
    }
    return symbol.Description(env.s.Cells(), word.RefIndex(sym))
}

// ECMA-262 20.4.3.3 Symbol.prototype.toString (sec-symbol.prototype.tostring)
/// SymbolDescriptiveString(ThisSymbolValue(this)), or a sentinel.
export SymbolToString(env: mut runtime.Env, this: word.Value): word.Value {
    // 1. Let sym be ? ThisSymbolValue(this value). 2. Return SymbolDescriptiveString(sym).
    sym := ThisSymbolValue(env, this)
    if word.IsSentinel(sym) {
        return sym
    }
    return DescriptiveString(env, sym)
}

// ECMA-262 20.4.3.3.1 SymbolDescriptiveString (sec-symboldescriptivestring)
/// "Symbol(" + the description + ")", or a sentinel.
export DescriptiveString(env: mut runtime.Env, sym: word.Value): word.Value {
    // 1. Let desc be sym's [[Description]] value. 2. If desc is undefined, set desc to the empty String.
    desc := symbol.Description(env.s.Cells(), word.RefIndex(sym))
    r_desc := SymRoot.Push(env.root_scope, desc)
    defer r_desc.Pop()
    // 3. Assert: desc is a String. 4. Return the string-concatenation of "Symbol(", desc, and ")".
    open := object.AtomString(env, "Symbol(")
    if word.IsSentinel(open) {
        return open
    }
    var r_s := SymRoot.Push(env.root_scope, open)
    defer r_s.Pop()
    if word.IsString(r_desc.Get()) {
        joined := object.Join(env, r_s.Get(), r_desc.Get())
        if word.IsSentinel(joined) {
            return joined
        }
        r_s.Set(joined)
    }
    close := object.AtomString(env, ")")
    if word.IsSentinel(close) {
        return close
    }
    return object.Join(env, r_s.Get(), close)
}

/// The native of Symbol.keyFor.
export KeyForNative(env: mut runtime.Env, fp: u64): word.Value {
    return KeyFor(env, runtime.Arg(&*env, fp, 0))
}

/// The native of the getter of Symbol.prototype.description.
export DescriptionNative(env: mut runtime.Env, fp: u64): word.Value {
    return Description(env, runtime.ThisArg(&*env, fp))
}

/// The native of Symbol.prototype.toString.
export ToStringNative(env: mut runtime.Env, fp: u64): word.Value {
    return SymbolToString(env, runtime.ThisArg(&*env, fp))
}

// ECMA-262 20.4.3.4 Symbol.prototype.valueOf (sec-symbol.prototype.valueof)
// ECMA-262 20.4.3.5 Symbol.prototype [ %Symbol.toPrimitive% ] (sec-symbol.prototype-%symbol.toprimitive%)
/// The native of Symbol.prototype.valueOf and of @@toPrimitive: 1. Return ? ThisSymbolValue(this value).
export ValueOfNative(env: mut runtime.Env, fp: u64): word.Value {
    return ThisSymbolValue(env, runtime.ThisArg(&*env, fp))
}
