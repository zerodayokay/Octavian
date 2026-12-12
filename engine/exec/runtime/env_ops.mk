// Why: global declarations, object-literal accessors, object allocation, and generic
// arithmetic/comparison operators execute through Env when exiting from Ray.
// What: internal handlers DeclareGlobalsAt, DefineMethodAt, NewObjectIn, OperatorAt,
// UnaryNumeric, and Not.
// How: delegates numeric and string operations through ToPrimitive/ToNumeric/ToString
// while rooting both operands in Temps across calls that may run script or collect.

import oct_base.bits
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.word
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.value
import stdmath = std.math

/// Offset of a constant entry's blob offset and length fields (oct_front.lumen's image.mk: u64 payload, i32 payload,
/// u32 a, u32 b, then the blob offset and length).
const ConstBlobAt: int = 20

// The payload of constant `k` of image `img` (its blob bytes); none past the section or for a blob outside the image,
// which only a corrupt image has (G1).
ConstBlob(img: []u8, k: u32): ?[]u8 from img {
    sec := bits.ReadU32LE(img, lumen.ImageDirOffset + 8 * lumen.ImageSecBlob) else {
        return none
    }
    consts := RayRt.Consts(img)
    at := lumen.ImageConstBytes * Cast[int](k)
    off := bits.ReadU32LE(consts, at + ConstBlobAt) else {
        return none
    }
    len := bits.ReadU32LE(consts, at + ConstBlobAt + 4) else {
        return none
    }
    start := Cast[int](sec) + Cast[int](off)
    end := start + Cast[int](len)
    if end > img.Len() {
        return none
    }
    return some(img[start..end])
}

/// Bytes of one GlobalDecls entry: the atom (u32) and the kind byte (oct_front.lumen's gen_body.mk).
const GlobalDeclBytes: int = 5

// ECMA-262 16.1.7 GlobalDeclarationInstantiation (sec-globaldeclarationinstantiation), for the DeclareGlobals of the
// frame at `fp` (`x`), whose constant lists every top-level `var`, function, `let` and `const` name of the script
// (Lumen's GlobalDeclVar, GlobalDeclFunction, GlobalDeclLet, GlobalDeclConst). Steps 1-2 are that list.
DeclareGlobalsAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    // 3-4. Every name is checked before any binding is created, so a refused script declares nothing.
    status := CheckGlobalDecls(env, fp, x)
    if word.IsSentinel(status) {
        return status
    }
    var i: int = 0
    for {
        // One entry per turn, its image borrow ending before the realm is written.
        e := GlobalDeclAt(&*env, fp, x, i) else {
            return word.Undefined
        }
        i += 1
        if IsLexicalDecl(e.kind) {
            // 15.b.i-ii. CreateImmutableBinding / CreateMutableBinding in the script scope, uninitialized.
            declared := env.realm.DeclareScriptLexical(e.atom, e.kind == lumen.GlobalDeclConst) else err {
                return Fault(env, err)
            }
            if !declared {
                // Step 3 accepted the name, so only a list naming it twice reaches here, which Prism refuses as an
                // early error (a corrupt image; G1: an internal error, never a panic).
                return InternalIn(env)
            }
            continue
        }
        r := CreateGlobalBinding(env, e.atom, e.kind == lumen.GlobalDeclFunction, false)
        if word.IsSentinel(r) {
            return r
        }
    }
}

// ECMA-262 9.1.1.4.14-15 CanDeclareGlobalVar and CanDeclareGlobalFunction.
// Configurable own properties can be replaced even on a non-extensible
// global object. An inherited property does not count.
CanDeclareGlobal(env: &Env, atom: u32, is_function: bool): bool {
    g := env.realm.GlobalObject()
    own := g.GetGlobalPropertyCell(atom) else {
        return g.IsExtensible()
    }
    attrs := own.cell.attrs
    if !is_function || (attrs & shape.AttrConfigurable) != 0 {
        return true
    }
    data := shape.AttrWritable | shape.AttrEnumerable
    return (attrs & (data | shape.AttrAccessor)) == data
}

// ECMA-262 9.1.1.4.16-17 CreateGlobalVarBinding and CreateGlobalFunctionBinding.
// The hoisted closure's SetGlobal supplies the value immediately after
// instantiation. Replace a configurable accessor without invoking its setter.
CreateGlobalBinding(env: mut Env, atom: u32, is_function: bool, deletable: bool): word.Value {
    var replace := false
    if own := env.realm.GlobalObject().GetGlobalPropertyCell(atom) {
        if !is_function || (own.cell.attrs & shape.AttrConfigurable) == 0 {
            return word.Undefined
        }
        replace = true
    }
    var attrs := shape.AttrWritable | shape.AttrEnumerable
    if deletable {
        attrs = attrs | shape.AttrConfigurable
    }
    defined := env.realm.DefineGlobalProperty(atom, word.Undefined, attrs, 0, NoEpoch) else err {
        return Fault(env, err)
    }
    if defined.IsNone() {
        return ThrowNamed(env, ErrorKind.TypeError, atom, " cannot be declared")
    }
    if replace {
        InvalidateGlobalIcForAtom(env, env.realm.Id(), atom)
    }
    return word.Undefined
}

// Steps 3-10. Lexical conflicts take precedence over property errors.
// GlobalObject cells are internal, so checking a property never calls JS.
CheckGlobalDecls(env: mut Env, fp: u64, x: &Exited): word.Value {
    var refused: ?u32 = none
    var i: int = 0
    for {
        e := GlobalDeclAt(&*env, fp, x, i) else {
            break
        }
        i += 1
        if IsLexicalDecl(e.kind) {
            if !env.realm.CanDeclareScriptLexical(e.atom) {
                return ThrowNamed(env, ErrorKind.SyntaxError, e.atom, " has already been declared")
            }
        } else if env.realm.GlobalObject().ScriptScope().Lookup(e.atom).IsSome() {
            return ThrowNamed(env, ErrorKind.SyntaxError, e.atom, " has already been declared")
        } else if !CanDeclareGlobal(&*env, e.atom, e.kind == lumen.GlobalDeclFunction) {
            refused = some(e.atom)
        }
    }
    if atom := refused {
        return ThrowNamed(env, ErrorKind.TypeError, atom, " cannot be declared")
    }
    return word.Undefined
}

// True for a `let` or `const` entry (the script scope's), false for a `var` or function (the global object's).
IsLexicalDecl(kind: u8): bool {
    return kind == lumen.GlobalDeclLet || kind == lumen.GlobalDeclConst
}

// One GlobalDecls entry: its name's atom and its kind byte.
struct GlobalDecl {
    atom: u32
    kind: u8
}

// Entry `i` of the DeclareGlobals constant of `x` in the frame at `fp`; none past the last.
GlobalDeclAt(env: &Env, fp: u64, x: &Exited, i: int): ?GlobalDecl {
    img := FrameImage(&*env.code, &*env.vs, fp) else {
        return none
    }
    blob := ConstBlob(img.Bytes(), Trunc[u32](x.ins.operands[0].val)) else {
        return none
    }
    at := i * GlobalDeclBytes
    if at + GlobalDeclBytes > blob.Len() {
        return none
    }
    atom := bits.ReadU32LE(blob, at) else {
        return none
    }
    return some(GlobalDecl(atom: atom, kind: blob[at + 4]))
}

// ECMA-262 15.4.5 MethodDefinitionEvaluation (sec-runtime-semantics-methoddefinitionevaluation)
// A method, getter or setter is installed using DefinePropertyOrThrow.
// In particular a computed static name can collide with the class's
// non-configurable prototype property.
DefineMethodAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    if !word.IsObject(In(&*env, fp, x, 0)) {
        return InternalIn(env)
    }
    // 1-6. Lumen has already evaluated the key. Both operands stay in
    // their live frame slots through MakeMethod and key conversion.
    SetClosureHomeObject(env, In(&*env, fp, x, 2), In(&*env, fp, x, 0))
    key := ToPropertyKey(env, In(&*env, fp, x, 1))
    if word.IsSentinel(key) {
        return key
    }
    k := KeyOf(env, key) else err {
        return Fault(env, err)
    }
    enumerable := (x.ins.operands[3].val & Cast[u32](lumen.DefineEnumerable)) != 0
    shown: u8 = if enumerable { shape.AttrEnumerable } else { 0 }
    f := In(&*env, fp, x, 2)
    // 7. A half descriptor preserves the other half of an existing accessor.
    var desc := DataDescriptor(f, shape.AttrWritable | shape.AttrConfigurable | shown)
    if x.ins.op != ops.Op.DefineMethod {
        getter := x.ins.op == ops.Op.DefineGetter
        half := if getter { DescGet } else { DescSet }
        desc = PropertyDescriptor(
            present: half | DescEnumerable | DescConfigurable,
            attrs: shape.AttrConfigurable | shown,
            value: word.Undefined,
            get: if getter { f } else { word.Undefined },
            set: if getter { word.Undefined } else { f },
        )
    }
    // 8. Propagate an abrupt completion before checking the success flag.
    r := DefineOwnProperty(env, word.RefIndex(In(&*env, fp, x, 0)), k, &desc)
    if word.IsSentinel(r) {
        return r
    }
    if r == word.False {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot define method on a non-configurable property")
    }
    return word.Undefined
}

// ECMA-262 13.2.5.4 (ObjectLiteral : { }) step 1: OrdinaryObjectCreate(%Object.prototype%). The literal's properties
// are its own Define ops.
// OCT: the blueprint's preallocated shape is L3's (VC4); the object starts at the root shape.
NewObjectIn(env: mut Env): word.Value {
    return NewOrdinaryObject(env, word.Undefined, realm.IntrinsicId.ObjectProto) else err {
        Fault(env, err)
    }
}

// The operators whose fast cases failed (a String, an Object, a number past int32's cases): ECMA-262 13.15.3
// ApplyStringOrNumericBinaryOperator, 7.2.12 IsLessThan, 7.2.13 IsLooselyEqual and the unary conversions, each
// through conversions (whose ToPrimitive may call script). An op with no path is an internal error.
OperatorAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    op := x.ins.op
    return match op {
        ops.Op.Add { AddValues(env, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.AddImm { AddValues(env, In(&*env, fp, x, 1), word.BoxInt32(Trunc[i32](x.ins.operands[2].val))) }
        ops.Op.Sub { Arith(env, op, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.SubImm { Arith(env, ops.Op.Sub, In(&*env, fp, x, 1), word.BoxInt32(Trunc[i32](x.ins.operands[2].val))) }
        ops.Op.Mul { Arith(env, op, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.Div { Arith(env, op, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.Mod { Arith(env, op, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.Exp { Arith(env, op, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.BitAnd { Arith(env, op, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.BitOr { Arith(env, op, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.BitXor { Arith(env, op, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.Shl { Arith(env, op, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.Sar { Arith(env, op, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.Shr { Arith(env, op, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.Inc { UnaryNumeric(env, op, In(&*env, fp, x, 1)) }
        ops.Op.Dec { UnaryNumeric(env, op, In(&*env, fp, x, 1)) }
        ops.Op.Neg { UnaryNumeric(env, op, In(&*env, fp, x, 1)) }
        ops.Op.BitNot { UnaryNumeric(env, op, In(&*env, fp, x, 1)) }
        ops.Op.ToNumber { ToNumber(env, In(&*env, fp, x, 1)) }
        ops.Op.ToNumeric { ToNumeric(env, In(&*env, fp, x, 1)) }
        ops.Op.ToString { ToString(env, In(&*env, fp, x, 1)) }
        ops.Op.ToPropertyKey { ToPropertyKey(env, In(&*env, fp, x, 1)) }
        ops.Op.Eq { IsLooselyEqual(env, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.Ne { Not(IsLooselyEqual(env, In(&*env, fp, x, 1), In(&*env, fp, x, 2))) }
        ops.Op.Lt { Less(IsLessThan(env, In(&*env, fp, x, 1), In(&*env, fp, x, 2), true), false) }
        ops.Op.Gt { Less(IsLessThan(env, In(&*env, fp, x, 2), In(&*env, fp, x, 1), false), false) }
        ops.Op.Le { Less(IsLessThan(env, In(&*env, fp, x, 2), In(&*env, fp, x, 1), false), true) }
        ops.Op.Ge { Less(IsLessThan(env, In(&*env, fp, x, 1), In(&*env, fp, x, 2), true), true) }
        _ { InternalIn(env) }
    }
}

// ECMA-262 unary numeric ops (`-`, `~`, `++`, `--`) supporting both Number and BigInt.
UnaryNumeric(env: mut Env, op: ops.Op, a: word.Value): word.Value {
    num := ToNumeric(env, a)
    if word.IsSentinel(num) {
        return num
    }
    if word.IsBigInt(num) {
        return BigIntUnary(env, op, num)
    }
    x := value.NumberValue(num)
    return match op {
        ops.Op.Inc { value.FromNumber(x + 1.0) }
        ops.Op.Dec { value.FromNumber(x - 1.0) }
        ops.Op.Neg { value.FromNumber(-x) }
        ops.Op.BitNot { word.BoxInt32(~bits.U32AsI32(ToUint32F64(x))) }
        _ { InternalIn(env) }
    }
}

// The Boolean not of a Boolean result, a sentinel as it is.
Not(r: word.Value): word.Value {
    if word.IsSentinel(r) {
        return r
    }
    return if r == word.True { word.False } else { word.True }
}

// 13.10.1's use of IsLessThan's result r: `<` and `>` answer true for True only; `<=` and `>=` (`negate`, which
// swapped the operands) answer false for True and for Undefined (a NaN operand).
Less(r: word.Value, negate: bool): word.Value {
    if word.IsSentinel(r) {
        return r
    }
    if negate {
        return if r == word.False { word.True } else { word.False }
    }
    return if r == word.True { word.True } else { word.False }
}

// ECMA-262 13.15.3 ApplyStringOrNumericBinaryOperator (sec-applystringornumericbinaryoperator), `+`. Two numbers or
// two Strings reserve nothing; an Object operand's ToPrimitive may run script and a Number's ToString allocates, so
// only those keep both operands in temporaries across it.
AddValues(env: mut Env, lval: word.Value, rval: word.Value): word.Value {
    if word.IsObject(lval) || word.IsObject(rval) || MixedConcat(lval, rval) {
        t := ReserveTopWith(env, &[lval, rval]) else {
            return word.Exc
        }
        defer Release(env, t)
        return AddRooted(env, &t)
    }
    // Primitives whose conversions allocate nothing while the other is live (an atom's ToString, a String's own).
    if word.IsString(lval) || word.IsString(rval) {
        return Concat(env, ToString(env, lval), ToString(env, rval))
    }
    return Arith(env, ops.Op.Add, lval, rval)
}

// True when one of two primitives is a String and the other a Number or BigInt, whose ToString makes a String (1.c.i-ii).
MixedConcat(a: word.Value, b: word.Value): bool {
    return (word.IsString(a) && (word.IsNumber(b) || word.IsBigInt(b))) ||
        ((word.IsNumber(a) || word.IsBigInt(a)) && word.IsString(b))
}

// AddValues over `lval` and `rval` in temporaries 0 and 1 of `t`, each conversion's result stored over its operand.
AddRooted(env: mut Env, t: &Temps): word.Value {
    // 1.a. Let lprim be ? ToPrimitive(lval). 1.b. Let rprim be ? ToPrimitive(rval).
    lprim := ToPrimitive(env, t.Load(&*env.vs, 0), Hint.Default)
    if word.IsSentinel(lprim) {
        return lprim
    }
    t.Store(mut *env.vs, 0, lprim)
    rprim := ToPrimitive(env, t.Load(&*env.vs, 1), Hint.Default)
    if word.IsSentinel(rprim) {
        return rprim
    }
    t.Store(mut *env.vs, 1, rprim)
    // 1.c. If lprim is a String or rprim is a String: i-ii. ToString of both; iii. their concatenation.
    if word.IsString(t.Load(&*env.vs, 0)) || word.IsString(rprim) {
        ls := ToString(env, t.Load(&*env.vs, 0))
        if word.IsSentinel(ls) {
            return ls
        }
        t.Store(mut *env.vs, 0, ls)
        rs := ToString(env, t.Load(&*env.vs, 1))
        return Concat(env, t.Load(&*env.vs, 0), rs)
    }
    // 1.d. Set lval to lprim and rval to rprim; then the numeric steps 2 to 8 (primitives: no script, no allocation).
    return Arith(env, ops.Op.Add, t.Load(&*env.vs, 0), rprim)
}

// 1.c.iii: the concatenation of Strings `ls` and `rs`, either a sentinel from its ToString.
// OCT: StrHeap.Concat keeps its operands rooted across its own allocation.
Concat(env: mut Env, ls: word.Value, rs: word.Value): word.Value {
    if word.IsSentinel(ls) || word.IsSentinel(rs) {
        return if word.IsSentinel(ls) { ls } else { rs }
    }
    joined := env.s.Concat(word.RefIndex(ls), word.RefIndex(rs)) else {
        return Fault(env, OutOfMemory)
    }
    return word.EncodeStringUnchecked(joined)
}

// ECMA-262 13.15.3 steps 3 to 8 for a numeric operator `op` (arithmetic, bitwise, shift, exp): ToNumeric of both,
// then Number::* (6.1.6.1) or BigInt::* (6.1.6.2). Roots both operands whenever either may allocate or hold a heap ref.
Arith(env: mut Env, op: ops.Op, a: word.Value, b: word.Value): word.Value {
    if word.IsReference(a) || word.IsReference(b) {
        t := ReserveTopWith(env, &[a, b]) else {
            return word.Exc
        }
        defer Release(env, t)
        return ArithRooted(env, op, &t)
    }
    return ArithIn(env, op, a, b)
}

// Arith with `a` in temporary 0 and `b` in temporary 1 of `t`, each conversion stored back (moving-GC safe).
ArithRooted(env: mut Env, op: ops.Op, t: &Temps): word.Value {
    lnum := ToNumeric(env, t.Load(&*env.vs, 0))
    if word.IsSentinel(lnum) {
        return lnum
    }
    t.Store(mut *env.vs, 0, lnum)
    rnum := ToNumeric(env, t.Load(&*env.vs, 1))
    if word.IsSentinel(rnum) {
        return rnum
    }
    t.Store(mut *env.vs, 1, rnum)
    return ApplyNumericBinary(env, op, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1))
}

// Arith's steps over primitive non-ref `a` and `b`.
ArithIn(env: mut Env, op: ops.Op, a: word.Value, b: word.Value): word.Value {
    b_r := elements.PushWordRoot(env.root_scope, b)
    defer b_r.Pop()
    lnum := ToNumeric(env, a)
    if word.IsSentinel(lnum) {
        return lnum
    }
    l_r := elements.PushWordRoot(env.root_scope, lnum)
    defer l_r.Pop()
    rnum := ToNumeric(env, b_r.Get())
    if word.IsSentinel(rnum) {
        return rnum
    }
    return ApplyNumericBinary(env, op, l_r.Get(), rnum)
}

// ECMA-262 6.1.6.1.3 Number::exponentiate (exact JS edge cases: abs(base)==1 && isInf(exp) -> NaN, exp==0 -> 1).
NumberPow(base: f64, exp: f64): f64 {
    if exp != exp {
        return stdmath.Nan
    }
    if exp == 0.0 {
        return 1.0
    }
    if base != base {
        return stdmath.Nan
    }
    if stdmath.IsInf(exp) && (base == 1.0 || base == -1.0) {
        return stdmath.Nan
    }
    return stdmath.Pow(base, exp)
}

ApplyNumericBinary(env: mut Env, op: ops.Op, lnum: word.Value, rnum: word.Value): word.Value {
    // 5. If Type(lnum) is not Type(rnum), throw a TypeError exception.
    if word.IsBigInt(lnum) != word.IsBigInt(rnum) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot mix BigInt and other types")
    }
    if word.IsBigInt(lnum) {
        return BigIntBinary(env, op, lnum, rnum)
    }
    // 6-8. Number::* (6.1.6.1).
    x := value.NumberValue(lnum)
    y := value.NumberValue(rnum)
    return match op {
        ops.Op.Add { value.FromNumber(x + y) }
        ops.Op.Sub { value.FromNumber(x - y) }
        ops.Op.Mul { value.FromNumber(x * y) }
        ops.Op.Div { value.FromNumber(x / y) }
        ops.Op.Mod { value.FromNumber(stdmath.Mod(x, y)) }
        ops.Op.Exp { value.FromNumber(NumberPow(x, y)) }
        ops.Op.BitAnd { word.BoxInt32(bits.U32AsI32(ToUint32F64(x) & ToUint32F64(y))) }
        ops.Op.BitOr { word.BoxInt32(bits.U32AsI32(ToUint32F64(x) | ToUint32F64(y))) }
        ops.Op.BitXor { word.BoxInt32(bits.U32AsI32(ToUint32F64(x) ^ ToUint32F64(y))) }
        ops.Op.Shl {
            shift := ToUint32F64(y) & 31
            word.BoxInt32(bits.U32AsI32(ToUint32F64(x) << shift))
        }
        ops.Op.Sar {
            shift := ToUint32F64(y) & 31
            word.BoxInt32(bits.U32AsI32(ToUint32F64(x)) >> shift)
        }
        ops.Op.Shr {
            shift := ToUint32F64(y) & 31
            res := ToUint32F64(x) >> shift
            if res <= 0x7FFF_FFFF { word.BoxInt32(Trunc[i32](res)) } else { word.Box(f64(res)) }
        }
        _ { InternalIn(env) }
    }
}
