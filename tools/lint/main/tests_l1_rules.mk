// Why: Tests `ordering-comments`, `raw-across-collect`, `cage-arith`, `trusted-get`, and `spec-header`/`spec-names` lint rules.
// What: `OrderFindings` and 17 `test` blocks exercising positive and negative fixtures for each rule.
// How: Plants rule violations (missing ordering pairs, raw values held across `mut Heap`, checked cage arithmetic, unmasked `TrustedTable` accesses, bad spec headers) and verifies clean cases pass.

import std.fs

// Runs `ordering-comments` over `text` as a file of `oct_exec.agents`.
OrderFindings(sys: &System, text: str): int {
    var f := List[Finding].New(sys.arena)
    sf := MakeSrc("oct_exec", "agents", "engine/exec/agents/slot.mk", "slot.mk", false, false, text)
    CheckOrderingCommentsFile(sys.arena, &sf, mut f).Must()
    for x in f.Items() {
        Assert(x.rule == "ordering-comments")
    }
    return f.Items().Len()
}

test "ordering-comments: missing comment, missing order, missing pair, relaxed without reason and order-less forms fail" (sys: &System) {
    // No comment above the operation.
    Assert(OrderFindings(sys, "F(s: &S) {\n    s.state.Store(1, atomic.Release)\n}\n") == 1)
    // A comment that does not name the order.
    Assert(OrderFindings(sys, "F(s: &S) {\n    // publishes the state; pairs with the acquire in G\n    s.state.Store(1, atomic.Release)\n}\n") == 1)
    // A release that names no operation it pairs with.
    Assert(OrderFindings(sys, "F(s: &S) {\n    // release; clears the slot\n    s.state.Store(1, atomic.Release)\n}\n") == 1)
    // A CAS whose comment names the failure order only.
    Assert(OrderFindings(sys, "F(s: &S) {\n    // acquire; pairs with the release in G\n    _ = s.state.CompareExchange(0, 1, atomic.AcqRel, atomic.Acquire)\n}\n") == 1)
    // A comment whose order is the paired operation's, not this one's.
    Assert(OrderFindings(sys, "F(s: &S) {\n    // acquire; pairs with the release in G\n    s.state.Store(1, atomic.Release)\n}\n") == 1)
    Assert(OrderFindings(sys, "F(s: &S): u32 {\n    // pairs with TryAcquireUser's increment\n    return s.users.Load(atomic.Acquire)\n}\n") == 1)
    // A relaxed access with no reason.
    Assert(OrderFindings(sys, "F(s: &S): u32 {\n    // relaxed\n    return s.n.Load(atomic.Relaxed)\n}\n") == 1)
    // oct_base.sync's wrappers are atomic operations too.
    Assert(OrderFindings(sys, "F(s: &S) {\n    Store32(mut eng, &s.w, 1, atomic.SeqCst)\n}\n") == 1)
    // Order-less atomic forms.
    Assert(OrderFindings(sys, "struct S {\n    n: atomic.AtomicInt\n}\n") == 1)
    Assert(OrderFindings(sys, "F(p: *u32) {\n    raw.Fence()\n}\n") == 1)
    Assert(OrderFindings(sys, "F() {\n    // seq_cst; pairs with seq_cst operations in the total order\n    raw.FenceOrd(4)\n}\n") == 1)
    // A blank line breaks the comment block from the operation.
    Assert(OrderFindings(sys, "F(s: &S) {\n    // release; pairs with the acquire in G\n\n    s.state.Store(1, atomic.Release)\n}\n") == 1)
    // An end-of-line comment does not satisfy the rule requiring a comment above the operation.
    Assert(OrderFindings(sys, "F(s: &S): u32 {\n    return s.n.Load(atomic.Relaxed) // relaxed; exclusive writer holds the stripe\n}\n") == 1)
    // An order on a continuation line cannot hide the call from the rule.
    Assert(OrderFindings(sys, "F(s: &S) {\n    // release; pairs with the acquire in G\n    s.state.Store(\n        1,\n        atomic.Release,\n    )\n}\n") == 1)
}

test "ordering-comments: 18.7's form, trailing comments, CAS pairs, stubs, strings and tests pass" (sys: &System) {
    ok := "F(s: &S) {\n    // release; pairs with the acquire in Flag.Seen\n    s.state.Store(1, atomic.Release)\n    // acq_rel on success, acquire on failure; pairs with ReleaseEngine's release store\n    _ = s.state.CompareExchange(0, 1, atomic.AcqRel, atomic.Acquire)\n    // relaxed; exclusive writer holds the stripe\n    _ = s.n.Load(atomic.Relaxed)\n    // seqcst; pairs with seq_cst operations in the total order\n    atomic.Fence(atomic.SeqCst)\n}\n"
    Assert(OrderFindings(sys, ok) == 0)
    // Order-named wrapper stubs state their memory order in their name and take no order argument.
    Assert(OrderFindings(sys, "F(addr: u64): u32 {\n    return shared_mem.LoadSeqCst32(addr)\n}\n") == 0)
    // An order passed to a helper, or named inside a string, is not an atomic operation.
    Assert(OrderFindings(sys, "F(a: &A, o: Order) {\n    Cas64WithFailure(a, 0, 1, atomic.Relaxed, o, false)\n    unsafe \"invariant: s.Load(atomic.Acquire) saw it; established by: G\" {}\n}\n") == 0)
    // test blocks assert without pairing comments.
    Assert(OrderFindings(sys, "test \"t\" {\n    s.state.Store(1, atomic.Release)\n}\n") == 0)
}

// RawFindings runs `raw-across-collect` over `text` as file `mod_dir` of `member`, with the callees RootsListing lists
// and the `Value` results ValueSample declares, both oct_heap.roots's (`text` reaches them through
// `import oct_heap.roots`).
RawFindings(sys: &System, member: str into sys, mod_dir: str into sys, perim: bool, text: str into sys): int {
    var sigs := NewHeapSigs(sys.arena)
    Assert(AddHeapSigsJson(sys.arena, RootsListing, mut sigs).Must())
    values := MakeSrc("oct_heap", "roots", "engine/heap/roots/roots.mk", "roots.mk", false, false, ValueSample)
    CollectValueResults(&values, mut sigs).Must()
    var f := List[Finding].New(sys.arena)
    sf := MakeSrc(member, mod_dir, "engine/exec/rt/rt.mk", "rt.mk", false, perim, text)
    imports := ParseFileImports(sys.arena, &MakeTestLayout(sys.arena).Must(), &sf).Must()
    CheckRawAcrossCollectFile(sys.arena, &sf, imports.Items(), &sigs, mut f).Must()
    for x in f.Items() {
        Assert(x.rule == "raw-across-collect")
    }
    return f.Items().Len()
}

// Sample `mk query sig --member oct_heap --json` listing showing functions taking `mut Heap`
// and which do not, a parameter of function type whose own result is a `Value`, a generated arm (Ray's), an
// `extern` function, and a test file's helper and a test generator's output, which are not the rule's. `sig` spells `word.Value` as `u64`
// (with aliased `word.Value` expanded to `u64`).
const RootsListing: str = "{\"version\":1,\"query\":\"sig\",\"member\":\"oct_heap\",\"complete\":true,\"missing\":[],\"functions\":[{\"name\":\"Heap.Cx\",\"module\":\"roots\",\"file\":\"roots/roots.mk\",\"line\":1,\"col\":1,\"sig\":\"export Heap.Cx(&self): &Cx from self\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"Heap.CxMut\",\"module\":\"roots\",\"file\":\"roots/roots.mk\",\"line\":1,\"col\":1,\"sig\":\"export Heap.CxMut(mut self): mut Cx from self\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"Heap.Grow\",\"module\":\"roots\",\"file\":\"roots/roots.mk\",\"line\":1,\"col\":1,\"sig\":\"export Heap.Grow(mut self, n: u64): OutOfMemory!void\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"BumpAllocLocal\",\"module\":\"roots\",\"file\":\"roots/roots.mk\",\"line\":1,\"col\":1,\"sig\":\"export BumpAllocLocal[T](c: &Cage, h: mut Heap, size: u64): OutOfMemory!Local[T]\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"Scrub\",\"module\":\"roots\",\"file\":\"roots/roots.mk\",\"line\":1,\"col\":1,\"sig\":\"export Scrub(ns: mut NoScript)\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"Peek\",\"module\":\"roots\",\"file\":\"roots/roots.mk\",\"line\":1,\"col\":1,\"sig\":\"export Peek(h: &Heap, v: u64): u32\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"Fetch\",\"module\":\"roots\",\"file\":\"roots/roots.mk\",\"line\":1,\"col\":1,\"sig\":\"export Fetch(h: &Heap, i: u32): OutOfMemory!u64\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"Decode\",\"module\":\"roots\",\"file\":\"roots/roots.mk\",\"line\":1,\"col\":1,\"sig\":\"export Decode(h: &Heap, i: u32): u64\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"Pick\",\"module\":\"roots\",\"file\":\"roots/roots.mk\",\"line\":1,\"col\":1,\"sig\":\"export Pick(f: fn(h: &Heap): u64, i: u32): u32\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"GenArm\",\"module\":\"roots\",\"file\":\"ray_gen/gen/x86_64-windows/gen.mk\",\"line\":1,\"col\":1,\"sig\":\"export GenArm(h: mut Heap, a: u64): u64\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":true,\"gen\":\"ray_gen/ray_gen.mk:5:1\"},{\"name\":\"octavian_poke\",\"module\":\"roots\",\"file\":\"roots/roots.mk\",\"line\":1,\"col\":1,\"sig\":\"export extern octavian_poke(p: u64)\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"SimulateCollect\",\"module\":\"roots\",\"file\":\"roots/tests_roots.mk\",\"line\":1,\"col\":1,\"sig\":\"SimulateCollect(h: mut Heap): ?u64\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"TestArm\",\"module\":\"roots\",\"file\":\"roots/gen/x86_64-windows/gen.mk\",\"line\":1,\"col\":1,\"sig\":\"TestArm(h: mut Heap)\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":true,\"gen\":\"roots/tests_gen.mk:3:1\"}]}"

// Declarations shaped like oct_heap.roots's: which return a `Value`, in one-line and multi-line signatures (mk fmt's
// form for a long one), one with a `requires` clause, one with a parameter of function type returning a `Value`, and
// multi-line ones whose closing line holds parentheses: a result of function type, and a contract on that line.
const ValueSample: str = "export Heap.CxMut(mut self): mut cx.Cx from self {\n    return mut *self.cx_ref\n}\nexport Peek(h: &Heap, v: word.Value): u32 {\n    return 0\n}\nexport Pick(f: fn(h: &Heap): word.Value, i: u32): u32 {\n    return 0\n}\nexport Fetch(\n    h: &Heap,\n    i: u32,\n): OutOfMemory!word.Value {\n    return 0\n}\nexport Decode(\n    h: &Heap,\n    i: u32,\n): word.Value\n    requires i > 0\n{\n    return 0\n}\nexport Opt(i: u32): ?Value {\n    return none\n}\nexport Wrap(\n    i: u32,\n): fn(x: u32): word.Value {\n    return Pick\n}\nexport Checked(\n    i: u32,\n): word.Value requires Ok(i) {\n    return 0\n}\n"

// RootsCall returns what `code`, a line of oct_heap.roots, may call.
RootsCall(sys: &System, sigs: &HeapSigs, code: str): CallKinds {
    no_imports := List[FileImport].New(sys.arena)
    caller := CallerFile(member: "oct_heap", mod_dir: "roots", imports: no_imports.Items(), owner: "", params: List[TypedParam].New(sys.arena))
    return ResolveCalls(code, sigs, &caller)
}

test "raw-across-collect: the declarations give the functions that return a Value (MKH-303)" (sys: &System) {
    var sigs := NewHeapSigs(sys.arena)
    values := MakeSrc("oct_heap", "roots", "engine/heap/roots/roots.mk", "roots.mk", false, false, ValueSample)
    CollectValueResults(&values, mut sigs).Must()
    for code in ["Fetch(&h, 1)", "Decode(&h, 1)", "Opt(1)", "Checked(1)"] {
        Assert(RootsCall(sys, &sigs, code).returns_value)
    }
    for code in ["h.CxMut()", "Peek(&h, 1)", "Pick(f, 1)", "Wrap(1)"] {
        Assert(!RootsCall(sys, &sigs, code).returns_value)
    }
    // A test file's declarations are not the rule's.
    var none_sigs := NewHeapSigs(sys.arena)
    tests := MakeSrc("oct_heap", "roots", "engine/heap/roots/tests_roots.mk", "tests_roots.mk", true, false, ValueSample)
    CollectValueResults(&tests, mut none_sigs).Must()
    Assert(!RootsCall(sys, &none_sigs, "Fetch(&h, 1)").returns_value)
}

test "raw-across-collect: the member listing gives the callees that take mut Heap" (sys: &System) {
    var sigs := NewHeapSigs(sys.arena)
    Assert(AddHeapSigsJson(sys.arena, RootsListing, mut sigs).Must())
    for code in ["BumpAllocLocal[ObjTag](&c, x, 16)", "h.CxMut()", "Scrub(x)", "h.Grow(1)", "GenArm(x, 1)"] {
        Assert(RootsCall(sys, &sigs, code).collects)
    }
    for code in ["h.Cx()", "Peek(&h, 1)", "Fetch(&h, 1)", "Decode(&h, 1)", "Pick(f, 1)", "octavian_poke(1)", "SimulateCollect(x)", "TestArm(x)"] {
        Assert(!RootsCall(sys, &sigs, code).collects)
    }
    Assert(!RootsCall(sys, &sigs, "Fetch(&h, 1)").returns_value)
}

test "raw-across-collect: a listing that is not complete, not version 1, not readable or not a listing is refused" (sys: &System) {
    var sigs := NewHeapSigs(sys.arena)
    partial := "{\"version\":1,\"query\":\"sig\",\"member\":\"oct_heap\",\"complete\":false,\"missing\":[\"F\"],\"functions\":[]}"
    Assert(!AddHeapSigsJson(sys.arena, partial, mut sigs).Must())
    later := "{\"version\":2,\"query\":\"sig\",\"member\":\"oct_heap\",\"complete\":true,\"missing\":[],\"functions\":[]}"
    Assert(!AddHeapSigsJson(sys.arena, later, mut sigs).Must())
    // An entry without the fields this rule reads (renamed, say) refuses the listing instead of listing no callee.
    renamed := "{\"version\":1,\"query\":\"sig\",\"member\":\"oct_heap\",\"complete\":true,\"missing\":[],\"functions\":[{\"fn\":\"Grow\",\"file\":\"roots/roots.mk\",\"signature\":\"export Grow(h: mut Heap)\",\"gen\":\"\"}]}"
    Assert(!AddHeapSigsJson(sys.arena, renamed, mut sigs).Must())
    Assert(!AddHeapSigsJson(sys.arena, "{\"query\":\"sig\",\"functions\":[]}", mut sigs).Must())
    // A listing without its member cannot say whose callees it lists.
    anonymous := "{\"version\":1,\"query\":\"sig\",\"complete\":true,\"missing\":[],\"functions\":[]}"
    Assert(!AddHeapSigsJson(sys.arena, anonymous, mut sigs).Must())
    Assert(!AddHeapSigsJson(sys.arena, "mk query: no such member", mut sigs).Must())
    // The complete, version 1 listing of a member with no functions is read, as no callees.
    empty := "{\"version\":1,\"query\":\"sig\",\"member\":\"oct_heap\",\"complete\":true,\"missing\":[],\"functions\":[]}"
    Assert(AddHeapSigsJson(sys.arena, empty, mut sigs).Must())
}

test "raw-across-collect: a heap member whose listing cannot be run is a finding, never an empty set" (sys: &System) {
    layout := MakeTestLayout(sys.arena).Must()
    files := List[SourceFile].New(sys.arena)
    var f := List[Finding].New(sys.arena)
    CheckRawAcrossCollectWorkspace(sys.arena, sys.io, ".", "no-such-dir/mk.exe", &layout, files.Items(), mut f).Must()
    // oct_heap, and oct_front and oct_jit, which reach it: one finding each, whether the OS refuses the start or the
    // start succeeds and the program exits non-zero.
    Assert(f.Items().Len() == 3)
    for x in f.Items() {
        Assert(x.rule == "raw-across-collect" && x.message.Has("mk query sig --member"))
    }
}

test "raw-across-collect: a raw word read after a call that takes mut Heap fails" (sys: &System) {
    // A Value parameter read after the call.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, a: word.Value): word.Value {\n    _ = BumpAllocLocal[ObjTag](&c, h, 16)\n    return a\n}\n") == 1)
    // A RefValue's word, then a mut self method of Heap.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, rv: RefValue): u64 {\n    w := rv.Word()\n    h.CxMut().js_depth = 1\n    return w\n}\n") == 1)
    // A cage index decoded from a Ref, then a call through mut NoScript.
    Assert(RawFindings(sys, "oct_object", "shape", false, "F(ns: mut NoScript, r: Ref[ObjTag]): u32 {\n    idx := r.Index()\n    Scrub(ns)\n    return idx +% 1\n}\n") == 1)
    // The function's own mut Heap handed to a callee the scan does not know (a generated one), and a local from a
    // function that returns a Value.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, a: word.Value): word.Value {\n    _ = Rt.SlowAdd(h, mut c, a, a)\n    return a\n}\n") == 1)
    Assert(RawFindings(sys, "oct_exec", "rt", false, "import oct_heap.roots\nF(h: mut roots.Heap): word.Value {\n    v := roots.Fetch(&h, 1).Must()\n    _ = RunT4(mut h, mut c, 0, 0)\n    return v\n}\n") == 1)
    // A generated arm (the member listing holds them) called through a heap that is not the function's parameter.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "import oct_heap.roots\nF(st: mut State, a: word.Value): word.Value {\n    _ = roots.GenArm(mut st.h, 1)\n    return a\n}\n") == 1)
    Assert(RawFindings(sys, "oct_exec", "rt", false, "import oct_heap.roots\nF(st: mut State, a: word.Value): word.Value {\n    _ = roots.TestArm(mut st.h)\n    return a\n}\n") == 0)
    // A slot loaded from the cage, multi-line signature.
    Assert(RawFindings(sys, "oct_exec", "agents", false, "F(\n    h: mut roots.Heap,\n    c: &Cage,\n) {\n    var v: word.Value = c.LoadValueSlot(b, 0, 16, 8)\n    _ = BumpAllocLocal[ObjTag](c, h, 16)\n    Use(v)\n}\n") == 1)
    // An optional Value, a named argument's value, a multi-line Heap method and a Value source with `requires`.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, a: ?word.Value): ?word.Value {\n    _ = BumpAllocLocal[ObjTag](&c, h, 16)\n    return a\n}\n") == 1)
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, a: word.Value): Pair {\n    _ = BumpAllocLocal[ObjTag](&c, h, 16)\n    return Pair(a: a, b: 2)\n}\n") == 1)
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, a: word.Value): word.Value {\n    h.Grow(16).Must()\n    return a\n}\n") == 1)
    // The parameter's type resolved through the import: oct_heap.roots's Heap.Grow and Heap.CxMut take `mut self`.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "import oct_heap.roots\nF(h: mut roots.Heap, a: word.Value): word.Value {\n    h.Grow(16).Must()\n    return a\n}\n") == 1)
    Assert(RawFindings(sys, "oct_exec", "rt", false, "import oct_heap.roots\nF(ns: &Shape, h: mut roots.Heap, a: word.Value): word.Value {\n    _ = Peek(&h, a)\n    h.CxMut().js_depth = 1\n    return a\n}\n") == 1)
    Assert(RawFindings(sys, "oct_exec", "rt", false, "import oct_heap.roots\nF(h: mut roots.Heap, a: word.Value): word.Value {\n    _ = h.Cx()\n    return a\n}\n") == 0)
    Assert(RawFindings(sys, "oct_exec", "rt", false, "import oct_heap.roots\nF(h: mut roots.Heap): word.Value {\n    v := roots.Decode(&h, 1)\n    roots.Scrub(h.NoScript())\n    return v\n}\n") == 1)
    // A call in a branch that does not return reaches the lines after it; so does one in a returning branch that a
    // `break` may leave first, and an earlier branch's call is not undone by a later returning branch.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, a: word.Value): word.Value {\n    if a == 0 {\n        _ = BumpAllocLocal[ObjTag](&c, h, 16)\n    }\n    return a\n}\n") == 1)
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, a: word.Value): word.Value {\n    for {\n        if a == 0 {\n            _ = BumpAllocLocal[ObjTag](&c, h, 16)\n            if b {\n                break\n            }\n            return 0\n        }\n    }\n    return a\n}\n") == 1)
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, a: word.Value): word.Value {\n    if a == 0 {\n        _ = BumpAllocLocal[ObjTag](&c, h, 16)\n    }\n    if b {\n        _ = BumpAllocLocal[ObjTag](&c, h, 16)\n        return 0\n    }\n    return a\n}\n") == 1)
    // An `else if` condition runs in the enclosing block, before its returning branch.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, a: word.Value): word.Value {\n    if b {\n        return 0\n    } else if BumpAllocLocal[ObjTag](&c, h, 16).ok {\n        return 1\n    }\n    return a\n}\n") == 1)
}

test "raw-across-collect: set again, never read, rooted handles and exempt modules pass" (sys: &System) {
    // Set again after the call.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, rv: RefValue): u64 {\n    var w := rv.Word()\n    _ = BumpAllocLocal[ObjTag](&c, h, 16)\n    w = Reload(h)\n    return w\n}\n") == 0)
    // A Local[word.Value] is a rooted handle, not a raw word; a call through &Heap does not collect.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, l: Local[word.Value], a: word.Value): u32 {\n    _ = Peek(&h, a)\n    _ = BumpAllocLocal[ObjTag](&c, h, 16)\n    return l.idx\n}\n") == 0)
    // A named argument's label is not a read of the local of that name.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, a: word.Value): Pair {\n    _ = BumpAllocLocal[ObjTag](&c, h, 16)\n    return Pair(a: 1, b: 2)\n}\n") == 0)
    // An error path's call reaches no line after its block: the block returns or fails.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "F(h: mut roots.Heap, a: word.Value): word.Value {\n    if a == 0 {\n        return Rt.SlowAdd(h, mut c, a, a)\n    }\n    v := Fetch(&h, 1) else {\n        _ = BumpAllocLocal[ObjTag](&c, h, 16)\n        fail OutOfMemory\n    }\n    return a\n}\n") == 0)
    bad := "F(h: mut roots.Heap, a: word.Value): word.Value {\n    _ = BumpAllocLocal[ObjTag](&c, h, 16)\n    return a\n}\n"
    // `oct_heap` perimeter, `oct_exec.ray_gen`, and `oct_checking.dispatch` are the only exempt modules.
    Assert(RawFindings(sys, "oct_heap", "halo", true, bad) == 0)
    Assert(RawFindings(sys, "oct_exec", "ray_gen", false, bad) == 0)
    Assert(RawFindings(sys, "oct_checking", "dispatch", false, bad) == 0)
    Assert(RawFindings(sys, "oct_heap", "roots", false, bad) == 1)
    Assert(RawFindings(sys, "oct_checking", "stress", false, bad) == 1)
    // A generator's quoted arm is generated code, exempt with the arms it becomes.
    quoted := "Gen(g: mut Gen) {\n    g.Add(quote {\n        export Arm(h: mut roots.Heap, a: word.Value): word.Value {\n            _ = BumpAllocLocal[ObjTag](&c, h, 16)\n            return a\n        }\n    })\n}\n"
    Assert(RawFindings(sys, "oct_front", "spectrum/gens", false, quoted) == 0)
    // test blocks are exempt.
    Assert(RawFindings(sys, "oct_exec", "rt", false, "test \"t\" (sys: &System) {\n    a := rv.Word()\n    _ = BumpAllocLocal[ObjTag](&c, h, 16)\n    Use(a)\n}\n") == 0)
}

// oct_heap's listing in RawWorkspaceFindings's workspace.
const HaloListing: str = "{\"version\":1,\"query\":\"sig\",\"member\":\"oct_heap\",\"complete\":true,\"missing\":[],\"functions\":[{\"name\":\"Run\",\"module\":\"halo\",\"file\":\"halo/halo.mk\",\"line\":1,\"col\":8,\"sig\":\"export Run(h: mut Heap, pc: u32): u64\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"}]}"

// RawWorkspaceFindings runs `raw-across-collect` over MakeTestLayout's workspace: oct_heap's listing holds
// `Run(mut Heap)`, oct_heap.halo declares its `Value` result, and `text` is a file of `member`.
RawWorkspaceFindings(sys: &System, member: str into sys, text: str into sys): int {
    layout := MakeTestLayout(sys.arena).Must()
    var files := List[SourceFile].New(sys.arena)
    files.Push(MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, "export Run(h: mut roots.Heap, pc: u32): word.Value {\n    return 0\n}\n")).Must()
    files.Push(MakeSrc(member, "main", "tools/x/main/main.mk", "main.mk", false, false, text)).Must()
    var sigs := NewHeapSigs(sys.arena)
    Assert(AddHeapSigsJson(sys.arena, HaloListing, mut sigs).Must())
    var f := List[Finding].New(sys.arena)
    CheckRawAcrossCollectMembers(sys.arena, &layout, &HeapMembers(sys.arena, &layout).Must(), files.Items(), mut sigs, mut f).Must()
    return f.Items().Len()
}

test "raw-across-collect: only the members that reach oct_heap are read, and a tool's `proc.Run` is not halo's" (sys: &System) {
    text := "import oct_heap.halo\nF(p: &Proc) {\n    res := halo.Run(p, 1)\n    again := halo.Run(p, 2)\n    Use(res.code, again.code)\n}\n"
    // oct_front depends on oct_heap and names oct_heap.halo's `Run`; oct_capi depends on nothing.
    Assert(RawWorkspaceFindings(sys, "oct_front", text) == 1)
    Assert(RawWorkspaceFindings(sys, "oct_capi", text) == 0)
    // `proc` names `std.proc`, not `oct_heap.halo`, so `proc.Run` is not a collecting callee.
    tool := "import std.proc\nF(p: &Proc) {\n    res := proc.Run(p, 1)\n    again := proc.Run(p, 2)\n    Use(res.code, again.code)\n}\n"
    Assert(RawWorkspaceFindings(sys, "oct_front", tool) == 0)
}

test "cage-arith: checked ops and failing Casts on L1's cell-header and block-table loads fail; u64 and wrapping pass" (sys: &System) {
    cases := [
        "F(c: &Cage, b: NurseryBounds, i: u32): u32 {\n    id := c.LoadShapeId(b, i, 16)\n    return id + 1\n}\n",
        "F(t: &BlockTable, c: &Cage, i: u32): i32 {\n    r := t.CellLoadRef32(c, i, 16, 8)\n    return Cast[i32](r)\n}\n",
        "F(c: &Cage, b: NurseryBounds, i: u32): u16 {\n    return c.LoadAux16(b, i, 16) * 2\n}\n",
        "F(c: &Cage, off: u64): u8 {\n    n := c.ReadObjectByte(off) - 1\n    return n\n}\n",
        "F(o: &Obj, i: u32): u32 {\n    s := LoadInlineSlot(o, i)\n    return s * 8\n}\n",
        "F(t: &BlockTable, c: &Cage, i: u32): u8 {\n    old := t.CellFetchOrGc(c, i, 16, 1)\n    return old + 1\n}\n",
        "F(c: &Cage, b: NurseryBounds, i: u32): u8 {\n    return c.FetchOrGc(b, i, 16, 1) - 1\n}\n",
        "F(c: &Cage, b: NurseryBounds, i: u32): u32 {\n    return cell.ElementsRef(c, b, i, 16) - 1\n}\n",
        "F(c: &Cage, b: NurseryBounds, i: u32): u8 {\n    k := cell.ElementsKind(c, b, i, 16)\n    return k * 2\n}\n",
        // Forwarding's old gc byte; a compare-and-swap's observed word, read as the tuple's member.
        "F(c: &Cage, b: NurseryBounds, i: u32): u8 {\n    old := c.ForwardCell(b, i, 16, 9)\n    return old + 1\n}\n",
        "F(c: &Cage, b: NurseryBounds, i: u32): u16 {\n    r := c.CasAux16(b, i, 16, 0, 7)\n    return r.value + 1\n}\n",
        "F(t: &BlockTable, c: &Cage, i: u32): u32 {\n    cas := t.CellCasU32(c, i, 16, 8, 0, 1)\n    return cas.value * 2\n}\n",
        // oct_object.cell's gc fetch and overflow reads, qualified or (in the module itself) not.
        "F(c: &Cage, b: NurseryBounds, i: u32): u8 {\n    return cell.SetGcFlags(c, b, i, 16, 1) + 1\n}\n",
        "F(c: &Cage, b: NurseryBounds, i: u32): u32 {\n    cap := OverflowCapacity(c, b, i, 16)\n    return cap * 8\n}\n",
        "F(c: &Cage, b: NurseryBounds, i: u32): u64 {\n    v := cell.LoadOverflowSlot(c, b, i, 16, 0)\n    return v - 1\n}\n",
        // A cage word added into another local.
        "F(c: &Cage, b: NurseryBounds, i: u32): u32 {\n    var total: u32 = 0\n    id := c.LoadShapeId(b, i, 16)\n    total += id\n    return total\n}\n",
        // A failing Cast of the read itself.
        "F(c: &Cage, b: NurseryBounds, i: u32): i8 {\n    return Cast[i8](c.LoadAux16(b, i, 16))\n}\n",
    ]
    for text in cases {
        var f := List[Finding].New(sys.arena)
        sf := MakeSrc("oct_heap", "trusted", "engine/heap/trusted/block_table.mk", "block_table.mk", false, true, text)
        CheckCageArithFile(sys.arena, &sf, mut f).Must()
        Assert(f.Items().Len() == 1 && f.Items()[0].rule == "cage-arith")
    }
    ok := "F(c: &Cage, b: NurseryBounds, i: u32): u64 {\n    id := c.LoadShapeId(b, i, 16)\n    n := Cast[u64](c.LoadAux16(b, i, 16))\n    g := c.LoadGc(b, i, 16)\n    return u64(id) *% 8 +% n * 2 +% u64(g +% 1)\n}\nG(s: &Shape): u32 {\n    id := s.ShapeId()\n    return id + 1\n}\nH(c: &Cage, b: NurseryBounds, i: u32, f: &Fwd): u64 {\n    r := c.CasAux16(b, i, 16, 0, 7)\n    var total: u64 = 0\n    if r.ok && total <= u64(r.value) {\n        total += u64(r.value)\n    }\n    _ = f.ForwardTo(i) + 1\n    return total\n}\nJ(t: &BlockTable, c: &Cage, i: u32, slot: u32, first: u32, found: []u32): bool {\n    return t.CellLoadRef32(c, i, 16, 8) != found[Cast[int](slot -% first)]\n}\n"
    var f_ok := List[Finding].New(sys.arena)
    sf_ok := MakeSrc("oct_heap", "cage", "engine/heap/cage/cell_header.mk", "cell_header.mk", false, true, ok)
    CheckCageArithFile(sys.arena, &sf_ok, mut f_ok).Must()
    Assert(f_ok.Items().Len() == 0)
}

// TrustedFindings runs `trusted-get` over `text` as a file of module `mod_dir` of oct_heap, beside another file of
// `oct_heap.trusted` declaring the `TrustedTable` instances in `InstancesSample`.
TrustedFindings(sys: &System, mod_dir: str into sys, text: str into sys): int {
    var files := List[SourceFile].New(sys.arena)
    files.Push(MakeSrc("oct_heap", "trusted", "engine/heap/trusted/tables.mk", "tables.mk", false, true, InstancesSample)).Must()
    files.Push(MakeSrc("oct_heap", mod_dir, "engine/heap/trusted/shape_table.mk", "shape_table.mk", false, true, text)).Must()
    var f := List[Finding].New(sys.arena)
    CheckTrustedGetWorkspace(sys.arena, files.Items(), mut f).Must()
    for x in f.Items() {
        Assert(x.rule == "trusted-get")
    }
    return f.Items().Len()
}

// `TrustedTable` instances declared as in the engine
// (function state records and shape table inline slots).
const InstancesSample: str = "export linear view struct ShapeTable {\n    slots: vm.TrustedTable[ShapeSlot]\n}\nexport linear struct CodeTable {\n    table: vm.TrustedTable[CodeTableEntry]\n}\nexport linear struct FnStateTable {\n    ptrs: vm.TrustedTable[u64]\n}\nexport linear struct BlockTable {\n    descs: vm.TrustedTable[BlockDesc]\n    chunk_sides: vm.TrustedTable[ChunkSideMeta]\n}\nexport linear struct ConcurrentTable {\n    descs: vm.TrustedTable[ConcurrentTableDesc]\n}\n"

test "trusted-get: each L1 instance read outside Get fails, declared in another file of its module" (sys: &System) {
    // The shape table and the code table's entries indexed directly; the function state records and the block
    // descriptors read through members that are not TrustedTable's methods.
    Assert(TrustedFindings(sys, "trusted", "export ShapeTable.Bad(&self, id: u32): ShapeSlot {\n    return self.slots[id]\n}\n") == 1)
    Assert(TrustedFindings(sys, "trusted", "export CodeTable.Bad(&self, i: u32): CodeTableEntry {\n    return self.table[i & 0xFF]\n}\n") == 1)
    Assert(TrustedFindings(sys, "trusted", "export FnStateTable.Bad(&self, i: u32): u64 {\n    return self.ptrs.UncheckedGet(i)\n}\n") == 1)
    Assert(TrustedFindings(sys, "trusted", "export BlockTable.Bad(&self, i: u32): BlockDesc {\n    _ = self.chunk_sides.base\n    return self.descs.UncheckedGet(i)\n}\n") == 2)
    // A raw alias of ConcurrentTable's table used outside its methods.
    Assert(TrustedFindings(sys, "trusted", "F(t: &ConcurrentTable, i: u32): u64 {\n    alias := mut *raw.Of(&t.descs)\n    return alias.base\n}\n") == 1)
    // Two tables annotated on one signature line: both are tracked.
    Assert(TrustedFindings(sys, "trusted", "F(a: &vm.TrustedTable[u32], b: &vm.TrustedTable[u64], i: u32): u64 {\n    _ = a.Get(i)\n    return b[i]\n}\n") == 1)
}

test "trusted-get: a parameter of a multi-line signature stays tracked" (sys: &System) {
    Assert(TrustedFindings(sys, "trusted", "GrowTo(\n    table: mut vm.TrustedTable[CodeTableEntry],\n    i: u32,\n): CodeTableEntry {\n    return table[i]\n}\n") == 1)
}

test "trusted-get: methods, a raw alias's Set, a same-named parameter and another module's same-named field pass" (sys: &System) {
    ok := "export CodeTable.Read(&self, i: u32): CodeTableEntry {\n    if i >= self.table.CommittedLen() {\n        return self.table.Get(0)\n    }\n    return self.table.Get(i)\n}\nF(t: &ConcurrentTable, g: u32, d: ConcurrentTableDesc) {\n    tbl_mut := mut *raw.Of(&t.descs)\n    _ = tbl_mut.Set(g, d)\n    cs := t.descs.Get(g)\n    _ = cs.run\n}\nReserve(table: mut vm.ReservationTable) {\n    _ = table.Reserve(1, 2, false)\n}\n"
    Assert(TrustedFindings(sys, "trusted", ok) == 0)
    // In-place shape-table slot access: `EntryAddr` and `ExactEntryAddr` mask indices like `Get`.
    slots := "export ShapeTable.Slot(&self, id: u32): u64 {\n    slot := self.slots.ExactEntryAddr(id) else {\n        _ = self.slots.GrowZeroed()\n        return self.slots.EntryAddr(id)\n    }\n    return slot\n}\n"
    Assert(TrustedFindings(sys, "trusted", slots) == 0)
    // In-place block descriptor fields accessed via `BlockTable.DescFieldAddr`.
    desc_fields := "BlockTable.DescFieldAddr(&self, block_idx: u32, field: int): ?uint {\n    base := self.descs.ExactEntryAddr(block_idx) else {\n        return none\n    }\n    return some(Trunc[uint](base) +% Cast[uint](field))\n}\n"
    Assert(TrustedFindings(sys, "trusted", desc_fields) == 0)
    // Fields are private to their module: oct_heap.halo's own `descs` is not oct_heap.trusted's table.
    Assert(TrustedFindings(sys, "halo", "export Sweep.Next(&self, i: u32): u32 {\n    return self.descs[i]\n}\n") == 0)
}

// The fixture: an extract shaped like the pinned spec.html (an intro, clauses, structured headers, an SDO, annexes).
const SpecFixture: str = "<emu-intro id=\"sec-intro\">\n<h1>Introduction</h1>\n</emu-intro>\n<emu-clause id=\"sec-scope\">\n  <h1>Scope</h1>\n</emu-clause>\n<emu-clause id=\"sec-ecmascript-data-types-and-values\">\n  <h1>ECMAScript Data Types and Values</h1>\n  <emu-clause id=\"sec-numeric-types-number-add\" type=\"numeric method\">\n    <h1>Number::add ( _x_, _y_ )</h1>\n  </emu-clause>\n</emu-clause>\n<emu-clause id=\"sec-abstract-operations\">\n  <h1>Abstract Operations</h1>\n  <emu-clause id=\"sec-type-conversion\">\n    <h1>Type Conversion</h1>\n    <emu-clause id=\"sec-toboolean\" type=\"abstract operation\">\n      <h1>\n        ToBoolean (\n          _argument_: an ECMAScript language value,\n        ): a Boolean\n      </h1>\n      <emu-alg>\n        1. If _argument_ is a Boolean, return _argument_.\n      </emu-alg>\n    </emu-clause>\n    <emu-clause id=\"sec-toint32\" type=\"abstract operation\">\n      <h1><span class=\"secnum\"></span>ToInt32 ( _argument_ )</h1>\n    </emu-clause>\n  </emu-clause>\n  <emu-clause id=\"sec-static-semantics-boundnames\" type=\"sdo\">\n    <h1>Static Semantics: BoundNames</h1>\n  </emu-clause>\n</emu-clause>\n<emu-annex id=\"sec-grammar-summary\">\n  <h1>Grammar Summary</h1>\n</emu-annex>\n<emu-annex id=\"sec-additional-ecmascript-features-for-web-browsers\" normative>\n  <h1>Additional ECMAScript Features for Web Browsers</h1>\n  <emu-annex id=\"sec-additional-built-in-properties\">\n    <h1>Additional Built-in Properties</h1>\n    <emu-annex id=\"sec-escape-string\">\n      <h1>escape ( _string_ )</h1>\n    </emu-annex>\n  </emu-annex>\n</emu-annex>\n"

const SpecFixtureTable: str = "# Written by `oct_lint spec-names` from the ECMA-262 specification pinned in tools/spec.version; do not edit by hand.\n# Each row: specification, algorithm, section, esid, separated by tabs.\n# commit: 828d35d0\nECMA-262\tNumber::add\t2.1\tsec-numeric-types-number-add\nECMA-262\tToBoolean\t3.1.1\tsec-toboolean\nECMA-262\tToInt32\t3.1.2\tsec-toint32\nECMA-262\tBoundNames\t3.2\tsec-static-semantics-boundnames\nECMA-262\tescape\tB.1.1\tsec-escape-string\n"

test "spec-names: the fixture extract gives every algorithm with its section and esid" (sys: &System) {
    out := GenerateSpecNames(sys.arena, SpecFixture, "828d35d0").Must()
    Assert(out == SpecFixtureTable)
    var f := List[Finding].New(sys.arena)
    t := ParseSpecNames(sys.arena, out, mut f).Must()
    Assert(f.Items().Len() == 0 && t.commit == "828d35d0" && t.rows.Len() == 5)
    to_int32 := "ToInt32"
    scope_name := "Scope"
    Assert(t.by_name.Has(&to_int32) && !t.by_name.Has(&scope_name))
    // Total on malformed text (G1): unclosed tags, stray closes, a heading never closed.
    for bad in ["<emu-clause id=\"x\"", "</emu-clause></emu-annex><emu-annex", "<emu-clause id=\"a\" type=\"t\"><h1>F (", "<", ""] {
        rows := ParseSpecClauses(sys.arena, bad).Must()
        Assert(rows.Len() == 0)
    }
    // A malformed table row is a finding.
    var f_bad := List[Finding].New(sys.arena)
    _ = ParseSpecNames(sys.arena, "ECMA-262\tToInt32\t7.1.6\n", mut f_bad).Must()
    Assert(f_bad.Items().Len() == 1 && f_bad.Items()[0].rule == "spec-header")
}

// SpecFindings runs `spec-header` over `text` as a file of oct_exec.runtime with table `table`.
SpecFindings(sys: &System, member: str into sys, text: str into sys, table: str into sys): int {
    var tf := List[Finding].New(sys.arena)
    t := ParseSpecNames(sys.arena, table, mut tf).Must()
    var f := List[Finding].New(sys.arena)
    sf := MakeSrc(member, "runtime", "engine/exec/runtime/convert.mk", "convert.mk", false, false, text)
    CheckSpecHeaderFile(sys.arena, &sf, &t, mut f).Must()
    for x in f.Items() {
        Assert(x.rule == "spec-header")
    }
    return f.Items().Len()
}

test "spec-header: form-only without a table, then the table's names, sections and esids" (sys: &System) {
    good := "/// Converts to int32.\n// ECMA-262 3.1.2 ToInt32 (sec-toint32)\nexport ToInt32(v: word.Value): i32 {\n    // 1. Let number be ? ToNumber(argument).\n    return 0\n}\n"
    malformed := ["// ECMA-262 ToInt32 (sec-toint32)\nexport ToInt32(v: word.Value): i32 {\n}\n", "// ECMA-262 3.1.2 ToInt32 sec-toint32\nexport ToInt32(v: word.Value): i32 {\n}\n", "// ECMA-262 3.1.2. ToInt32 ()\nexport ToInt32(v: word.Value): i32 {\n}\n"]
    // Without rows: the form only.
    Assert(SpecFindings(sys, "oct_exec", good, "") == 0)
    for text in malformed {
        Assert(SpecFindings(sys, "oct_exec", text, "") == 1)
    }
    Assert(SpecFindings(sys, "oct_exec", "export ToInt32(v: word.Value): i32 {\n}\n", "") == 0)
    // Outside oct_exec the rule does not look.
    Assert(SpecFindings(sys, "oct_base", malformed[0], "") == 0)
    // With rows: a named algorithm lacks its header; a header's section or esid is not the pinned text's.
    Assert(SpecFindings(sys, "oct_exec", good, SpecFixtureTable) == 0)
    Assert(SpecFindings(sys, "oct_exec", "export Rt.ToBoolean(v: word.Value): bool {\n}\n", SpecFixtureTable) == 1)
    Assert(SpecFindings(sys, "oct_exec", "// ECMA-262 7.1.6 ToInt32 (sec-toint32)\nexport ToInt32(v: word.Value): i32 {\n}\n", SpecFixtureTable) == 1)
    Assert(SpecFindings(sys, "oct_exec", "// ECMA-262 3.1.2 ToInt32 (sec-touint32)\nexport ToInt32(v: word.Value): i32 {\n}\n", SpecFixtureTable) == 1)
}

// The fixture's git blob, as `git hash-object` names it.
const SpecFixtureBlob: str = "76e469c2f0c0522bdb29e718f781d1a0096d08fd"

// PinText returns a tools/spec.version text pinning ECMA-262 commit `commit` with spec.html's blob `blob`.
PinText(a: &Arena, commit: str, blob: str): str from a {
    return a.Fmt("ecma262_commit: {c}\necma262_checkout_default: ..\\ext\\ecma262\necma262_files: spec.html (git blob {b}) and its tables\n", (c: commit, b: blob)).Must()
}

test "spec-names: git blob names, and where the pinned text is read" (sys: &System) {
    a := sys.arena
    // `git hash-object` of the empty file and of the fixture.
    Assert(GitBlobSha1(a, "".AsBytes()).Must() == "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391")
    Assert(GitBlobSha1(a, SpecFixture.AsBytes()).Must() == SpecFixtureBlob)
    pin := SpecPin(commit: "828d35d0", checkout_default: "..\\ext\\ecma262", blob: SpecFixtureBlob)
    // --spec, then the environment's directory, then the pin's default checkout from the root.
    Assert(SpecTextPath(a, "r", "x/spec.html", "env", &pin).Must() == "x/spec.html")
    Assert(SpecTextPath(a, "r", "", "env", &pin).Must() == "env/spec.html")
    Assert(SpecTextPath(a, "r", "", "", &pin).Must() == "r/../ext/ecma262/spec.html")
    no_default := SpecPin(commit: "828d35d0", checkout_default: "", blob: "")
    Assert(SpecTextPath(a, "r", "", "", &no_default).Must() == "")
    // The pin file's prose names the blob.
    Assert(BlobInFiles("spec.html (git blob f43b0859) and its three emu-import tables") == "f43b0859")
    Assert(BlobInFiles("spec.html and its tables") == "")
    // The pinned blob passes; another text, or a pin naming no blob, is refused.
    Assert(PinnedTextProblem(a, SpecFixture, "p", &pin).Must() == "")
    Assert(PinnedTextProblem(a, "<emu-clause>", "p", &pin).Must().Len() > 0)
    Assert(PinnedTextProblem(a, SpecFixture, "p", &no_default).Must().Len() > 0)
}

test "spec-names: the up-to-date check fails once the pinned text is on disk and the table differs" (sys: &System) {
    a := sys.arena
    tmp := fs.TempDir(a, sys.io).Must()
    root := JoinPath(a, tmp, "oct_lint_spec_names_test").Must()
    fs.RemoveAll(sys.io, root) else {}
    fs.MakeDirAll(sys.io, JoinPath(a, root, "tools/lint").Must()).Must()
    defer {
        fs.RemoveAll(sys.io, root) else {}
    }
    pin_path := JoinPath(a, root, "tools/spec.version").Must()
    fs.WriteAll(sys.io, pin_path, PinText(a, "828d35d0", SpecFixtureBlob).AsBytes()).Must()
    table_path := JoinPath(a, root, SpecNamesPath).Must()
    fs.WriteAll(sys.io, table_path, SpecNamesHeader.AsBytes()).Must()
    // The text is found through the environment's directory, as OCT_ECMA262_DIR names it.
    env_dir := root
    spec_path := JoinPath(a, root, "spec.html").Must()

    // No text and no rows: form-only, no finding, and the run says the text was not found.
    var f0 := List[Finding].New(a)
    t0 := LoadSpecTable(a, sys.io, root, "", env_dir, mut f0).Must()
    Assert(f0.Items().Len() == 0 && t0.rows.Len() == 0 && !t0.source.found && t0.source.path == spec_path)

    // The text lands and the table is still empty: the switch cannot stay off.
    fs.WriteAll(sys.io, spec_path, SpecFixture.AsBytes()).Must()
    var f1 := List[Finding].New(a)
    t1 := LoadSpecTable(a, sys.io, root, "", env_dir, mut f1).Must()
    Assert(f1.Items().Len() == 1 && f1.Items()[0].rule == "spec-header" && t1.source.found)

    // Written from the text at the pin: up to date.
    fs.WriteAll(sys.io, table_path, SpecFixtureTable.AsBytes()).Must()
    var f2 := List[Finding].New(a)
    t2 := LoadSpecTable(a, sys.io, root, "", env_dir, mut f2).Must()
    Assert(f2.Items().Len() == 0 && t2.rows.Len() == 5)

    // The text on disk is not the pinned blob: refused, whatever the table says.
    fs.WriteAll(sys.io, pin_path, PinText(a, "828d35d0", "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391").AsBytes()).Must()
    var f_blob := List[Finding].New(a)
    _ = LoadSpecTable(a, sys.io, root, "", env_dir, mut f_blob).Must()
    Assert(f_blob.Items().Len() == 1 && f_blob.Items()[0].file == SpecVersionPath)

    // The pin moves: the rows' commit differs and the table is stale.
    fs.WriteAll(sys.io, pin_path, PinText(a, "0123abcd", SpecFixtureBlob).AsBytes()).Must()
    var f3 := List[Finding].New(a)
    _ = LoadSpecTable(a, sys.io, root, "", env_dir, mut f3).Must()
    Assert(f3.Items().Len() == 2)

    // The text leaves again: rows from another commit still fail.
    fs.RemoveAll(sys.io, spec_path) else {}
    var f4 := List[Finding].New(a)
    _ = LoadSpecTable(a, sys.io, root, "", env_dir, mut f4).Must()
    Assert(f4.Items().Len() == 1)
}
