// Why: Tests qualifier-based callee resolution and `mut Env` / `mut Heap` collection tracking for `raw-across-collect`.
// What: `ExecListing`, `ValueListing`, `ExecLayout`, `ExecFindings`, and six `test` blocks.
// How: Uses synthetic `oct_exec` and `oct_object` signature listings to test module/receiver disambiguation and `TierHooks.enter_fn` calls.

// Sample `mk query sig --member oct_exec --json` listing: `oct_exec.rt`
// `Rt.ToBoolean` takes `mut Heap`; oct_exec.runtime's `ToBoolean` and `Call`, and oct_exec.builtins.json's
// `Parser.Expect`, and a member-root file's `Pump` (module `main` to `mk query sig`), take `mut Env`.
const ExecListing: str = "{\"version\":1,\"query\":\"sig\",\"member\":\"oct_exec\",\"complete\":true,\"missing\":[],\"functions\":[{\"name\":\"Rt.ToBoolean\",\"module\":\"rt\",\"file\":\"rt/convert.mk\",\"line\":24,\"col\":8,\"sig\":\"export Rt.ToBoolean(h: mut Heap, argument: u64): u64\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"ToBoolean\",\"module\":\"runtime\",\"file\":\"runtime/conversions.mk\",\"line\":109,\"col\":8,\"sig\":\"export ToBoolean(env: mut Env, argument: u64): u64\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"Call\",\"module\":\"runtime\",\"file\":\"runtime/invoke.mk\",\"line\":1,\"col\":8,\"sig\":\"export Call(env: mut Env, f: u64, this: u64, args: []u64): u64\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"Parser.Expect\",\"module\":\"builtins.json\",\"file\":\"builtins/json/parse.mk\",\"line\":102,\"col\":1,\"sig\":\"Parser.Expect(mut self, env: mut Env, want: u8): u64\",\"contracts\":[],\"exported\":false,\"impl\":\"\",\"generated\":false,\"gen\":\"\"},{\"name\":\"Pump\",\"module\":\"main\",\"file\":\"pump.mk\",\"line\":1,\"col\":8,\"sig\":\"export Pump(env: mut Env)\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"}]}"

// oct_object.value's `ToBoolean`, which takes a word and returns a `BoolResult`: it never collects.
const ValueListing: str = "{\"version\":1,\"query\":\"sig\",\"member\":\"oct_object\",\"complete\":true,\"missing\":[],\"functions\":[{\"name\":\"ToBoolean\",\"module\":\"value\",\"file\":\"value/value.mk\",\"line\":19,\"col\":8,\"sig\":\"export ToBoolean(w: u64): BoolResult\",\"contracts\":[],\"exported\":true,\"impl\":\"\",\"generated\":false,\"gen\":\"\"}]}"

// ExecFindings runs `raw-across-collect` over `text` as a file of oct_exec's module `mod_dir`, with ExecListing's and
// ValueListing's callees; its imports resolve against a layout where oct_exec and oct_object are members.
ExecFindings(sys: &System, mod_dir: str into sys, text: str into sys): int {
    var sigs := NewHeapSigs(sys.arena)
    Assert(AddHeapSigsJson(sys.arena, ExecListing, mut sigs).Must())
    Assert(AddHeapSigsJson(sys.arena, ValueListing, mut sigs).Must())
    layout := ParseMakeWorkspace(sys.arena, ExecLayout).Must()
    sf := MakeSrc("oct_exec", mod_dir, "engine/exec/x/x.mk", "x.mk", false, false, text)
    imports := ParseFileImports(sys.arena, &layout, &sf).Must()
    var f := List[Finding].New(sys.arena)
    CheckRawAcrossCollectFile(sys.arena, &sf, imports.Items(), &sigs, mut f).Must()
    return f.Items().Len()
}

const ExecLayout: str = "MEMBERS = [\n    (\"engine/heap\", \"oct_heap\", \"2 heap\", [], [], [], [], []),\n    (\"engine/object\", \"oct_object\", \"3 object\", [\"oct_heap\"], [], [], [], []),\n    (\"engine/exec\", \"oct_exec\", \"5 exec\", [\"oct_object\"], [], [], [], []),\n]\nMODULES = [\n    (\"oct_heap\", \"word\", \"word\", []),\n    (\"oct_object\", \"value\", \"value\", []),\n    (\"oct_exec\", \"runtime\", \"runtime\", []),\n    (\"oct_exec\", \"rt\", \"rt\", []),\n    (\"oct_exec\", \"builtins/json\", \"json\", []),\n]\n"

test "raw-across-collect: a callee of the same name in another module or type is not the one called" (sys: &System) {
    // oct_object.value's ToBoolean takes a word: no collection point, though runtime's and Rt's take `mut Env` and
    // `mut Heap` (the bare-name rule found one here).
    collide := "import oct_object.value\nF(st: &State, a: word.Value): word.Value {\n    _ = value.ToBoolean(a)\n    return a\n}\n"
    Assert(ExecFindings(sys, "runtime", collide) == 0)
    Assert(ExecFindings(sys, "builtins/json", collide) == 0)
    // An unqualified call names the file's own module: oct_exec.rt declares no free `ToBoolean`.
    Assert(ExecFindings(sys, "rt", "F(st: mut State, a: word.Value): word.Value {\n    _ = ToBoolean(mut st.env, a)\n    return a\n}\n") == 0)
    // A field named like an import is a receiver (`x.value.ToBoolean`), and a receiver calls only methods that take
    // `self`: Rt's ToBoolean does not.
    Assert(ExecFindings(sys, "runtime", "import oct_object.value\nF(x: &X, a: word.Value): word.Value {\n    _ = x.value.ToBoolean(a)\n    return a\n}\n") == 0)
}

test "raw-across-collect: a receiver's method is its type's: `self`'s, or a parameter's" (sys: &System) {
    // oct_front.prism has a `Parser.Expect` too, which takes no `mut Env`; here an rt `Parser` stands for it.
    method := "Parser.Parse(mut self, a: word.Value): word.Value {\n    _ = self.Expect(1)\n    return a\n}\n"
    Assert(ExecFindings(sys, "builtins/json", method) == 1)
    Assert(ExecFindings(sys, "rt", method) == 0)
    param := "import builtins.json\nF(p: mut json.Parser, a: word.Value): word.Value {\n    _ = p.Expect(1)\n    return a\n}\n"
    Assert(ExecFindings(sys, "rt", param) == 1)
    Assert(ExecFindings(sys, "rt", "F(p: mut Parser, a: word.Value): word.Value {\n    _ = p.Expect(1)\n    return a\n}\n") == 0)
    // A receiver whose type the function does not say may be any type's: a local, a field.
    Assert(ExecFindings(sys, "rt", "F(st: &State, a: word.Value): word.Value {\n    _ = st.parser.Expect(1)\n    return a\n}\n") == 1)
}

test "raw-across-collect: a raw word held across a call through mut runtime.Env fails" (sys: &System) {
    // The callee takes `mut Env` (the listing says so), whatever the argument's spelling.
    Assert(ExecFindings(sys, "builtins/json", "import runtime\nF(st: mut State, a: word.Value, args: []word.Value): word.Value {\n    _ = runtime.Call(mut st.env, a, a, args)\n    return a\n}\n") == 1)
    // The file's own module, unqualified: oct_exec.runtime's ToBoolean takes `mut Env`.
    Assert(ExecFindings(sys, "runtime", "F(st: mut State, a: word.Value): word.Value {\n    _ = ToBoolean(mut st.env, a)\n    return a\n}\n") == 1)
    // A member-root file (oct_lint's module `.`) calls its own `Pump` (the listing's module `main`).
    pump := "F(st: mut State, a: word.Value): word.Value {\n    Pump(mut st.env)\n    return a\n}\n"
    Assert(ExecFindings(sys, ".", pump) == 1)
    Assert(ExecFindings(sys, "rt", pump) == 0)
    // A `mut Env` parameter handed whole to any call (a native through the seam), plain, `mut` or `mut *`.
    Assert(ExecFindings(sys, "builtins/json", "F(env: mut runtime.Env, f: word.Value): word.Value {\n    _ = env.call(env, f, f, args)\n    return f\n}\n") == 1)
    Assert(ExecFindings(sys, "builtins/json", "F(env: mut Env, f: word.Value): word.Value {\n    _ = Native(mut *env, f)\n    return f\n}\n") == 1)
    Assert(ExecFindings(sys, "builtins/json", "F(env: mut Env, f: word.Value): word.Value {\n    Native(mut env, f)\n    return f\n}\n") == 1)
}

test "raw-across-collect: a raw word held across a call through mut Heap still fails" (sys: &System) {
    // Rt's method, named by its type, takes `mut Heap`, though the argument is no parameter.
    Assert(ExecFindings(sys, "rt", "F(st: mut State, a: word.Value): word.Value {\n    _ = Rt.ToBoolean(mut st.h, a)\n    return a\n}\n") == 1)
}

test "raw-across-collect: TierHooks.enter_fn can collect and produces a raw value" (sys: &System) {
    // The indirect call is absent from the signature listing. A returned value must be rooted across another call.
    hook := "TierHooks.Witness(&self, env: mut Env): word.Value {\n    enter_fn := self.enter_fn\n    v := enter_fn(0, env, 1, 2)\n    _ = enter_fn(0, env, 1, 2)\n    return v\n}\n"
    Assert(ExecFindings(sys, "runtime", hook) == 1)
    Assert(ExecFindings(sys, "rt", hook) == 0)
}

test "raw-across-collect: a value read again after a call through mut Env, and shared borrows, pass" (sys: &System) {
    Assert(ExecFindings(sys, "builtins/json", "import runtime\nF(env: mut Env, a: word.Value, args: []word.Value): word.Value {\n    var v := a\n    _ = runtime.Call(env, a, a, args)\n    v = Reload(&*env)\n    return v\n}\n") == 0)
    // `&*env` and a field of the environment are not the environment handed to a call.
    Assert(ExecFindings(sys, "builtins/json", "F(env: mut Env, a: word.Value): word.Value {\n    _ = Peek(&*env, a)\n    h := runtime.HeapOf(mut *env.s)\n    return a\n}\n") == 0)
}
