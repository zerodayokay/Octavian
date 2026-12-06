// Why: Resolves heap-member callees and call-site qualifiers for the `raw-across-collect` lint rule.
// What: `Callee`, `HeapSigs`, `CallKinds`, `CallScope`, `CallerFile`, `TypedParam`, `NewHeapSigs`, `AddCallee`, `PushTypedParams`, and `ResolveCalls`.
// How: Chains callees by name and disambiguates qualified module, type, and receiver calls so non-collecting helpers are not confused with collecting ones.

// One function or method of a heap member: its member, its module (`mk query sig`'s dotted `builtins.json`, or a
// declaration's directory `builtins/json`), the type it is a method of ("" for a function), whether a receiver can
// call it (it takes `self`), whether it may collect and whether it returns a raw `Value`, and the index of the next
// callee of the same name (-1: none).
struct Callee {
    member: str
    module: str
    owner: str
    has_self: bool
    collects: bool
    returns_value: bool
    next: int
}

// The workspace's callees the rule needs, chained by name from `by_name`.
struct HeapSigs {
    callees: List[Callee]
    by_name: Map[str, int]
}

// What the calls of a line may do.
struct CallKinds {
    collects: bool
    returns_value: bool
}

// How a call names its callee: a function of one module (`member`, `module`), a method of type `owner` declared in
// that module, or, called on a receiver whose type the function does not say, a method of any type.
struct CallScope {
    kind: u8
    member: str
    module: str
    owner: str
}

const ScopeModule: u8 = 0
const ScopeType: u8 = 1
const ScopeReceiver: u8 = 2

// The file being walked, as its calls need it: its own module, which an unqualified call or type names, its imports
// (rules_surface.mk's ParseFileImports), and the function being walked: the type it is a method of ("": none) and its
// parameters' types, which say what a receiver is.
struct CallerFile {
    member: str
    mod_dir: str
    imports: []FileImport
    owner: str
    params: List[TypedParam]
}

// A parameter of the function being walked and its type's text (`mut runtime.Env`).
struct TypedParam {
    name: str
    ty: str
}

const ScopeAny: CallScope = CallScope(kind: ScopeReceiver, member: "", module: "", owner: "")

// CallerFile.Enter starts function `owner` (a method's type, or "").
CallerFile.Enter(mut self, owner: str into self) {
    self.owner = owner
    self.params.Clear()
}

// PushTypedParams adds the parameters of a signature fragment with their types (up to each one's `,` or `)`).
PushTypedParams(code: str into params, params: mut List[TypedParam]): OutOfMemory!void {
    for i in 0..code.Len() {
        p := ParamAt(code, i)
        if p.name.Len() > 0 {
            try params.Push(TypedParam(name: p.name, ty: p.ty[0..FirstParamEnd(p.ty)]))
        }
    }
}

NewHeapSigs(a: &Arena): HeapSigs from a {
    return HeapSigs(callees: List[Callee].New(a), by_name: Map[str, int].New(a))
}

// SameModule returns true if two spellings of a module path name one module: `.` and `/` separate the same segments.
// A member's root files are module `.` to oct_lint's scan and `main` to `mk query sig`.
SameModule(x: str, y: str): bool {
    if IsRootModule(x) || IsRootModule(y) {
        return IsRootModule(x) && IsRootModule(y)
    }
    xb := x.AsBytes()
    yb := y.AsBytes()
    if xb.Len() != yb.Len() {
        return false
    }
    for i in 0..xb.Len() {
        if xb[i] != yb[i] && !(IsModuleSep(xb[i]) && IsModuleSep(yb[i])) {
            return false
        }
    }
    return true
}

IsRootModule(m: str): bool {
    return m == "." || m == "main"
}

IsModuleSep(b: u8): bool {
    return b == ByteDot || b == ByteSlash
}

// AddCallee records `c` under `name`; its flags join those of the entry for the same callee when there is one (a
// function's listing says it collects, its declaration that it returns a `Value`).
AddCallee(sigs: mut HeapSigs, name: str into sigs, c: Callee into sigs): OutOfMemory!void {
    head := if h := sigs.by_name.Get(&name) { *h } else { -1 }
    var i := head
    for i >= 0 {
        e := mut sigs.callees[i]
        if e.member == c.member && e.owner == c.owner && SameModule(e.module, c.module) {
            e.has_self = e.has_self || c.has_self
            e.collects = e.collects || c.collects
            e.returns_value = e.returns_value || c.returns_value
            return
        }
        i = e.next
    }
    var added := c
    added.next = head
    try sigs.callees.Push(added)
    try sigs.by_name.Set(name, sigs.callees.Len() - 1)
}

// CallScope.Names returns true if callee `c` is one the scope can name.
CallScope.Names(&self, c: &Callee): bool {
    if self.kind == ScopeReceiver {
        return c.has_self
    }
    return c.owner == self.owner && c.member == self.member && SameModule(c.module, self.module)
}

// CallerFile.ScopeOf returns the scope of the call whose name starts at `start` in `code`: unqualified, the file's
// own module; after an import's name, that module; after a type (`Rt.F`, `roots.Heap.F`), `self` or a parameter of
// a known type, that type's methods; after any other expression (`env.realm.Get`, `x.Must().F`), a receiver.
CallerFile.ScopeOf(&self, code: str, start: int): CallScope from self, code {
    if start == 0 || code.AsBytes()[start - 1] != ByteDot {
        return CallScope(kind: ScopeModule, member: self.member, module: self.mod_dir, owner: "")
    }
    q := IdentEndingAt(code, start - 1)
    qs := start - 1 - q.Len()
    if q.Len() == 0 {
        return ScopeAny
    }
    if qs > 0 && code.AsBytes()[qs - 1] == ByteDot {
        // `alias.Type.F`; any other `x.q.F` is a field's method.
        return if IsTypeName(q) { self.TypeScope(IdentEndingAt(code, qs - 1), q) } else { ScopeAny }
    }
    if IsTypeName(q) {
        return self.TypeScope("", q)
    }
    if q == "self" && self.owner.Len() > 0 {
        return self.TypeScope("", self.owner)
    }
    if imp := self.Import(q) {
        return CallScope(kind: ScopeModule, member: imp.member, module: imp.norm_mod, owner: "")
    }
    for p in self.params.Items() {
        if p.name == q {
            return self.ParamScope(p.ty)
        }
    }
    return ScopeAny
}

// CallerFile.Import returns the import the file names `alias`.
CallerFile.Import(&self, alias: str): ?&FileImport from self {
    for i in 0..self.imports.Len() {
        if self.imports[i].alias == alias {
            return some(&self.imports[i])
        }
    }
    return none
}

// CallerFile.TypeScope returns the methods of type `ty`, of the module import `alias` names ("": the file's own).
CallerFile.TypeScope(&self, alias: str, ty: str): CallScope from self, ty {
    if alias.Len() == 0 {
        return CallScope(kind: ScopeType, member: self.member, module: self.mod_dir, owner: ty)
    }
    imp := self.Import(alias) else {
        return ScopeAny
    }
    return CallScope(kind: ScopeType, member: imp.member, module: imp.norm_mod, owner: ty)
}

// CallerFile.ParamScope returns the methods of a parameter's type (`mut runtime.Env`, `&Parser`, `?&Cage`); a
// receiver of a type it cannot read (a slice, a function, a primitive) may be any.
CallerFile.ParamScope(&self, ty: str): CallScope from self, ty {
    var t := ty
    for {
        if HasPrefix(t, "mut ") {
            t = TrimSpace(t[4..t.Len()])
        } else if HasPrefix(t, "&") || HasPrefix(t, "*") || HasPrefix(t, "?") {
            t = t[1..t.Len()]
        } else {
            break
        }
    }
    first := IdentStartingAt(t, 0)
    if first.Len() < t.Len() && t.AsBytes()[first.Len()] == ByteDot {
        second := IdentStartingAt(t, first.Len() + 1)
        return if IsTypeName(second) { self.TypeScope(first, second) } else { ScopeAny }
    }
    return if IsTypeName(first) { self.TypeScope("", first) } else { ScopeAny }
}

// IsTypeName returns true if `id` is capitalised, as CS names types.
IsTypeName(id: str): bool {
    return id.Len() > 0 && id.AsBytes()[0] >= ByteUpperA && id.AsBytes()[0] <= ByteUpperZ
}

// ResolveCalls returns what the calls on `code` may do: each call's name looked up, and the callees its scope names
// joined.
ResolveCalls(code: str, sigs: &HeapSigs, caller: &CallerFile): CallKinds {
    var out := CallKinds(collects: false, returns_value: false)
    var pos := 0
    for {
        c := NextCall(code, pos)
        if c.start < 0 {
            return out
        }
        pos = c.end
        name := code[c.start..c.end]
        // TierHooks.Enter calls through a function value with mut Env and has no queried callee.
        // EnterJit and TierHooks.Enter themselves are collected from their signatures.
        if name == "enter_fn" && caller.member == "oct_exec" && caller.mod_dir == "runtime" &&
            caller.owner == "TierHooks" && QualifierOf(code, c.start) == "" {
            out.collects = true
            out.returns_value = true
            continue
        }
        head := sigs.by_name.Get(&name) else {
            continue
        }
        named := caller.ScopeOf(code, c.start)
        var i := *head
        for i >= 0 {
            e := &sigs.callees[i]
            if named.Names(e) {
                out.collects = out.collects || e.collects
                out.returns_value = out.returns_value || e.returns_value
            }
            i = e.next
        }
    }
}
