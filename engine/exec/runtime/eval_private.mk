// Why: Only direct eval inherits the caller's private environment.
// What: Collect visible names for parsing and close over their identities.
// How: Copy spellings from pinned atoms. The verified image refers to
// closure slots, so no movable word survives compilation outside a root.

import oct_front.lumen
import oct_front.prism
import oct_heap.word
import oct_object.cell

EvalPrivateNames(env: &Env, a: &Arena, caller_fp: ?u64): OutOfMemory![]prism.EvalPrivateName from a {
    var names := List[prism.EvalPrivateName].New(a)
    if fp := caller_fp {
        if img := FrameImage(&*env.code, &*env.vs, fp) {
            bytes := img.Bytes()
            cl := env.s.Cells()
            for i in 0..lumen.ImageNameCount(bytes) {
                slot := lumen.ImageName(bytes, i) else { continue }
                if slot.place != lumen.NamePlace.Private {
                    continue
                }
                span := cl.SpanOf(slot.atom) else { continue }
                raw := cl.SpanBytes(span) else { continue }
                name := str.From(raw) else { continue }
                try names.Push(prism.EvalPrivateName(name: try a.Dup(name), capture: slot.index))
            }
        }
    }
    return names.Done()[..]
}

ParseWithCallerNames(a: &Arena, src: prism.Source into a, opts: prism.ParseOptions, names: []prism.EvalPrivateName): prism.ParseResultError!prism.ParseUnit from a, src {
    if names.Len() != 0 {
        return try prism.ParseDirectEval(a, src, opts, names)
    }
    return try prism.ParseSource(a, src, opts)
}

HasInheritedPrivate(bytes: []u8): bool {
    for j in 0..lumen.ImageCaptureCount(bytes) {
        if d := lumen.ImageCapture(bytes, j) {
            if d.src_kind == lumen.CaptureSrc.ParentCapture {
                return true
            }
        }
    }
    return false
}

// An eval with private uses needs a callee holding its own compact capture
// list. Preserve the enclosing method separately for super references.
EvalClosure(env: mut Env, fp: u64, fn_index: u32, t: &Temps, home_slot: u64): word.Value {
    img := env.code.States().Verified(fn_index) else {
        return InternalIn(env)
    }
    bytes := img.Bytes()
    if !HasInheritedPrivate(bytes) {
        return t.Load(&*env.vs, home_slot)
    }
    info := lumen.ImageFunction(bytes) else {
        return InternalIn(env)
    }
    spec := ClosureHeader(info: info, t: cell.InstanceMethodFunction, n: lumen.ImageCaptureCount(bytes), lexical_home: false)
    return NewClosure(env, fp, 0, fn_index, t.Load(&*env.vs, home_slot), &spec) else err {
        Fault(env, err)
    }
}
