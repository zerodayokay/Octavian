// Why: Arrow functions and direct eval share the nearest function's
// receiver, new.target and super binding, including an unbound receiver.
// What: LexicalContext, LexicalCallee, ReceiverBinding and BindSuperResult.
// How: Read the tail of Lumen's verified name table and the live frame.
// Only a derived receiver needs a mutable cell across lexical boundaries.

import oct_front.lumen
import oct_heap.stack
import oct_heap.word
import oct_object.closure

struct LexicalContext {
    flags: u16
    arrow: bool
    eval_closure: bool
    receiver: u32
    target: u32
}

// Name slots for a lexical receiver and optional new.target are appended
// by FnGen.AddNames. No atom lookup, stack walk or parent-frame pin.
ContextOf(env: &Env, fp: u64): LexicalContext {
    var ctx := LexicalContext(flags: 0, arrow: false, eval_closure: false, receiver: NoAtom, target: NoAtom)
    img := FrameImage(&*env.code, &*env.vs, fp) else { return ctx }
    bytes := img.Bytes()
    info := lumen.ImageFunction(bytes) else { return ctx }
    ctx.flags = lumen.ImageFlags(bytes)
    ctx.eval_closure = info.kind == lumen.FunctionKind.Eval && HasInheritedPrivate(bytes)
    ctx.arrow = info.kind == lumen.FunctionKind.Arrow || info.kind == lumen.FunctionKind.AsyncArrow
    if (ctx.flags & lumen.FlagLexicalThis) == 0 {
        return ctx
    }
    end := lumen.ImageNameCount(bytes)
    if receiver := lumen.ImageName(bytes, end - 1) {
        if (ctx.arrow && receiver.place == lumen.NamePlace.Capture) || (!ctx.arrow && receiver.place == lumen.NamePlace.Cell) {
            ctx.receiver = receiver.index
        }
    }
    if ctx.arrow && (ctx.flags & lumen.FlagEvalNewTarget) != 0 {
        if target := lumen.ImageName(bytes, end - 2) {
            if target.place == lumen.NamePlace.Capture {
                ctx.target = target.index
            }
        }
    }
    return ctx
}

// For an arrow using super, [[HomeObject]] holds the lexical function,
// which owns both the actual home object and any instance initializers.
LexicalCallee(env: &Env, fp: u64, ctx: &LexicalContext): word.Value {
    callee := env.vs.ReadFrameCell(fp, stack.CellCallee)
    if (ctx.arrow || ctx.eval_closure) && word.IsObject(callee) {
        return ReadHomeObjectIn(env, word.RefIndex(callee))
    }
    return callee
}

LexicalNewTarget(env: mut Env, fp: u64, ctx: &LexicalContext): word.Value {
    if ctx.target != NoAtom {
        return OwnCapture(env, fp, ctx.target)
    }
    return env.vs.ReadFrameCell(fp, stack.CellNewTarget)
}

// No TDZ check when passing a binding on to eval or another closure.
ReceiverBinding(env: mut Env, fp: u64, ctx: &LexicalContext): word.Value {
    if ctx.receiver == NoAtom {
        return env.vs.ReadReg(fp, 0)
    }
    if ctx.arrow {
        return OwnCapture(env, fp, ctx.receiver)
    }
    return env.vs.ReadReg(fp, ctx.receiver)
}

LexicalContext.SharedThis(&self): bool {
    return self.receiver != NoAtom && (self.flags & lumen.FlagEvalSuperCall) != 0
}

// ECMA-262 9.1.1.3.4 GetThisBinding (sec-function-environment-records-getthisbinding)
ReceiverValue(env: mut Env, fp: u64, ctx: &LexicalContext): word.Value {
    v := ReceiverBinding(env, fp, ctx)
    if ctx.SharedThis() {
        return LoadCellIn(env, v, true)
    }
    if closure.IsTdz(v) {
        return ThrowIn(env, ErrorKind.ReferenceError, "Must call super constructor in derived class before accessing 'this'")
    }
    return v
}

// Reload after GetPrototypeOf and key coercion have been allowed to run JS.
SuperReceiver(env: mut Env, fp: u64): word.Value {
    ctx := ContextOf(&*env, fp)
    return ReceiverValue(env, fp, &ctx)
}

// ECMA-262 9.1.1.3.1 BindThisValue (sec-bindthisvalue)
// The base constructor has run. Reject duplicate binding before running
// field initializers, which may themselves call closures that read this.
BindSuperResult(env: mut Env, fp: u64, ctx: &LexicalContext, t: &Temps, result: u64): word.Value {
    if ctx.SharedThis() {
        cur := LoadCellIn(env, ReceiverBinding(env, fp, ctx), false)
        if word.IsSentinel(cur) {
            return cur
        }
        if !closure.IsTdz(cur) {
            return ThrowIn(env, ErrorKind.ReferenceError, "Super constructor may only be called once")
        }
        cell := ReceiverBinding(env, fp, ctx)
        return StoreCellIn(env, cell, t.Load(&*env.vs, result), false)
    }
    bound := BindThisIn(env, env.vs.ReadReg(fp, 0), t.Load(&*env.vs, result))
    if word.IsSentinel(bound) {
        return bound
    }
    env.vs.WriteReg(fp, 0, bound)
    return word.Undefined
}
