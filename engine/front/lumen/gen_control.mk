// Why: break, continue, and return must unwind enclosing iterator, with/dynenv, using, and finally
// contexts without emitting backward non-loop jumps.
//
// What: CompletionNormal, CompletionThrow, CompletionJumpBase, and FnGen jump-context routing helpers.
//
// How: maintains a stack of active JumpCtx scopes and emits deferred exit stubs after each protected
// range so every non-loop exit jump remains strictly forward.

import prism
import spectrum.ops
import std.build

// What a jump context is.
enum CtxKind {
    // A loop: `break` and `continue` target it.
    Loop
    // A `for-of` loop: as Loop, and leaving it by `break` or by crossing it closes its iterator.
    Iter
    // A `for await-of` loop: as Iter, and leaving it awaits AsyncIteratorClose.
    AsyncIter
    // An array binding or assignment pattern interrupted by Generator.return.
    Pattern
    // A `switch`: an unlabelled `break` targets it.
    Switch
    // A labelled statement that is not a loop: only a labelled `break` targets it.
    Labelled
    // A scope that pushed a DynEnv entry: leaving restores `dynenv` from `reg_a`.
    DynScope
    // A `try` with a `finally`: leaving runs the finally block first.
    Finally
}

// One enclosing statement a jump may target or must unwind through.
struct JumpCtx {
    kind: CtxKind
    id: u32
    // Its labels: pending_labels[labels_start..labels_end].
    labels_start: u32
    labels_end: u32
    break_label: LabelId
    continue_label: LabelId
    // Iter, AsyncIter, Pattern: the iterator record; DynScope: the saved outer entry; Finally: the completion kind.
    reg_a: u32
    // Finally: the completion value. Pattern: the iterator record's done register.
    reg_b: u32
    // Finally: the label of the finally block.
    entry: LabelId
    // The length of the open routes list when the context opened: its own routes are made after.
    routes_start: u32
}

// A jump that leaves through context `owner`'s exit stub, then continues to `target` (a context
// index, or -1 for the return label), to its continue label when `cont`.
struct Route {
    owner: u32
    target: i32
    cont: bool
    stub: LabelId
}

/// A `finally` completion kind: normal completion falls through SwitchCompletion.
export const CompletionNormal: i32 = 0
/// A `finally` completion kind: a throw, which GetPending sets and SwitchCompletion rethrows.
export const CompletionThrow: i32 = 1
/// The first `finally` completion kind naming a jump: the i-th exit route of the `try` is this
/// plus i, a case of the SwitchCompletion table (a `return` is a route to the return label).
export const CompletionJumpBase: i32 = 2

// Whether leaving a context of `kind` needs an exit stub.
Unwinds(kind: CtxKind): bool {
    return kind == CtxKind.Iter || kind == CtxKind.AsyncIter || kind == CtxKind.Pattern ||
        kind == CtxKind.DynScope || kind == CtxKind.Finally
}

// Opens a jump context.
FnGen.OpenCtx(mut self, kind: CtxKind, brk: LabelId, cont: LabelId, labels: LabelRange, reg_a: u32, reg_b: u32): GenError!void {
    id := self.ctx_serial
    self.ctx_serial += 1
    try self.ctx.Push(JumpCtx(
        kind: kind,
        id: id,
        labels_start: labels.start,
        labels_end: labels.end,
        break_label: brk,
        continue_label: cont,
        reg_a: reg_a,
        reg_b: reg_b,
        entry: brk,
        routes_start: Trunc[u32](self.routes.Len()),
    ))
}

// Opens a context that no jump targets, only unwinds through.
FnGen.PushCtx(mut self, kind: CtxKind, reg_a: u32, reg_b: u32): GenError!void {
    none_l := try self.Label()
    try self.OpenCtx(kind, none_l, none_l, self.NoLabels(), reg_a, reg_b)
}

// Closes the innermost context, which has no exit stubs.
FnGen.PopCtx(mut self) {
    _ = self.ctx.Pop()
}

// Takes the closed context `c`'s routes, in the order they were made, out of the routes list,
// which holds only open contexts' routes so no scan grows with function size.
// O(n)). Every route made while `c` was open is its own: a jump out of `c` meets `c` first
// (ExitTarget), and inner contexts took theirs when they closed. They are copied, since the
// stubs `c` emits next add routes to the list.
FnGen.TakeRoutes(mut self, c: &JumpCtx): OutOfMemory![]Route from self.a {
    var out := List[Route].New(self.a)
    start := int(c.routes_start)
    for i in start..self.routes.Len() {
        r := self.routes.Items()[i]
        if build.Profile != build.ProfileKind.Release {
            // INVARIANT ROUTES-OWNED: see above.
            Assert(r.owner == c.id)
        }
        try out.Push(r)
    }
    self.routes.Truncate(start)
    return out.Done()[..]
}

// Closes the innermost iterator, pattern or DynScope context and emits its exit stubs: each undoes
// the context (IterClose; the saved `dynenv`) and continues its jump outward.
FnGen.CloseUnwindCtx(mut self): GenError!void {
    c := self.ctx.Pop() else {
        fail GenInternal(pos: self.pos)
    }
    routes := try self.TakeRoutes(&c)
    if routes.Len() == 0 {
        return
    }
    // Patterns and DynScope fall through here. An Iter/AsyncIter loop ends in its `Loop`.
    is_iter := c.kind == CtxKind.Iter || c.kind == CtxKind.AsyncIter
    after := try self.Label()
    if !is_iter {
        try self.Jump(after)
    }
    self_index := Trunc[i32](self.ctx.Len())
    for r in routes {
        try self.Bind(r.stub)
        if c.kind == CtxKind.Iter {
            try self.E1(ops.Op.IterClose, OpReg(c.reg_a))
        } else if c.kind == CtxKind.AsyncIter {
            try self.EmitAsyncIterClose(c.reg_a, false)
        } else if c.kind == CtxKind.Pattern {
            skip := try self.Label()
            try self.CondJump(ops.Op.JmpTrue, c.reg_b, skip)
            try self.E1(ops.Op.IterClose, OpReg(c.reg_a))
            try self.Bind(skip)
        } else {
            try self.Move(self.lay.dynenv_reg, c.reg_a)
        }
        if r.target == self_index {
            try self.Jump(c.break_label)
        } else {
            try self.JumpOut(r.target, r.cont)
        }
    }
    if !is_iter {
        try self.Bind(after)
    }
}

// Whether any open context must unwind on a jump out.
FnGen.HasUnwinding(&self): bool {
    for c in self.ctx.Items() {
        if Unwinds(c.kind) {
            return true
        }
    }
    return false
}

// Jumps from here to context `t`'s break label (or continue label when `cont`), or to the
// return label when `t` is -1, through the exit stub of the innermost context that must unwind.
FnGen.JumpOut(mut self, t: i32, cont: bool): GenError!void {
    try self.Jump(try self.ExitTarget(t, cont))
}

// The one label a jump from here to `t` (as JumpOut) goes to: the exit stub of the innermost
// context it must unwind, else its target itself. Every such label is bound later, so the jump
// is forward (LV13).
FnGen.ExitTarget(mut self, t: i32, cont: bool): GenError!LabelId {
    var u: i32 = -1
    var i := Trunc[i32](self.ctx.Len()) - 1
    for i >= 0 && i >= t {
        c := self.ctx.Items()[int(i)]
        if i == t {
            // Breaking out of a for-of / for-await-of closes its own iterator; continuing does not.
            if (c.kind == CtxKind.Iter || c.kind == CtxKind.AsyncIter) && !cont {
                u = i
            }
            break
        }
        if Unwinds(c.kind) {
            u = i
            break
        }
        i -= 1
    }
    if u >= 0 {
        return try self.RouteStub(u, t, cont)
    }
    if t < 0 {
        return try self.ReturnLabel()
    }
    c := self.ctx.Items()[int(t)]
    return if cont { c.continue_label } else { c.break_label }
}

// The exit stub of context `u` for a jump to `t`, made on first use; `u`'s routes were all made
// after it opened.
FnGen.RouteStub(mut self, u: i32, t: i32, cont: bool): GenError!LabelId {
    owner := self.ctx.Items()[int(u)].id
    for i in int(self.ctx.Items()[int(u)].routes_start)..self.routes.Len() {
        r := self.routes.Items()[i]
        if r.owner == owner && r.target == t && r.cont == cont {
            return r.stub
        }
    }
    stub := try self.Label()
    try self.routes.Push(Route(owner: owner, target: t, cont: cont, stub: stub))
    return stub
}

// The return label, made on first use (the epilogue binds it).
FnGen.ReturnLabel(mut self): GenError!LabelId {
    if l := self.ret_label {
        return l
    }
    l := try self.Label()
    self.ret_label = some(l)
    return l
}

// `break` and `continue` (14.8, 14.9): the labelled target, or the innermost loop (or switch,
// for `break`).
FnGen.BreakStmt(mut self, n: prism.AstNode, cont: bool): GenError!void {
    var i := Trunc[i32](self.ctx.Len()) - 1
    for i >= 0 {
        c := self.ctx.Items()[int(i)]
        is_loop := c.kind == CtxKind.Loop || c.kind == CtxKind.Iter || c.kind == CtxKind.AsyncIter
        hit := if n.a != prism.NoAtom {
            self.HasLabel(&c, n.a)
        } else if cont {
            is_loop
        } else {
            is_loop || c.kind == CtxKind.Switch
        }
        if hit {
            try self.JumpOut(i, cont)
            return
        }
        i -= 1
    }
    fail GenInternal(pos: n.pos)
}

// Whether context `c` carries the label `atom`.
FnGen.HasLabel(&self, c: &JumpCtx, atom: u32): bool {
    for k in int(c.labels_start)..int(c.labels_end) {
        if self.pending_labels.Items()[k] == atom {
            return true
        }
    }
    return false
}

// A range of pending_labels.
struct LabelRange {
    start: u32
    end: u32
}

// No labels.
FnGen.NoLabels(&self): LabelRange {
    n := Trunc[u32](self.pending_labels.Len())
    return LabelRange(start: n, end: n)
}

// The labels the loop being entered carries, taken once.
FnGen.TakeLabels(mut self): LabelRange {
    r := LabelRange(start: self.label_start, end: self.label_end)
    n := Trunc[u32](self.pending_labels.Len())
    self.label_start = n
    self.label_end = n
    return r
}

// `l1: l2: stmt` (14.13): a loop takes the labels as its own; any other statement gets a
// context that a labelled `break` leaves.
FnGen.LabelledStmt(mut self, node: u32): GenError!void {
    start := Trunc[u32](self.pending_labels.Len())
    var cur := node
    for self.br.nodes[int(cur)].kind == prism.NodeKind.LabelledStmt {
        try self.pending_labels.Push(self.br.nodes[int(cur)].a)
        cur = self.br.nodes[int(cur)].b
    }
    end := Trunc[u32](self.pending_labels.Len())
    body := self.br.nodes[int(cur)]
    is_loop := match body.kind {
        .WhileStmt | .DoWhileStmt | .ForStmt | .ForInStmt | .ForOfStmt { true }
        _ { false }
    }
    if is_loop {
        self.label_start = start
        self.label_end = end
        try self.Stmt(cur)
    } else {
        brk := try self.Label()
        try self.OpenCtx(CtxKind.Labelled, brk, brk, LabelRange(start: start, end: end), NoReg, NoReg)
        try self.Stmt(cur)
        self.PopCtx()
        try self.Bind(brk)
    }
    for Trunc[u32](self.pending_labels.Len()) > start {
        _ = self.pending_labels.Pop()
    }
    n := Trunc[u32](self.pending_labels.Len())
    self.label_start = n
    self.label_end = n
}
