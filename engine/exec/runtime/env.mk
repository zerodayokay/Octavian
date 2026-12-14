// Why: runtime object, property, call, and GC operations need unified access to the
// agent's heap, shapes, atoms, realm, VM stack, code table, jobs, and host hooks.
// What: Names, InternNames, Env, FirstGlintBudget, HostScript, HeapOf, KeysOf,
// CallFunction, and Fault.
// How: interns common property/symbol names at startup, pairs the agent Cx with AgentPoke
// for safe heap borrows, and routes calls through CallFunction.

import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_platform.vm
import stdrt = std.runtime

/// The atoms the paths compare keys with and the Error objects name, interned once when the environment is made, so
/// no path interns on its own: an access of `length` is one compare.
export struct Names {
    /// The atom `length` (E10, EX5).
    export length: u32
    /// Interned names of TypedArray metadata accessors.
    export byte_length: u32
    /// The byteOffset atom.
    export byte_offset: u32
    /// The buffer atom.
    export buffer: u32
    /// Key for JSON serialization hooks, interned once for the agent.
    export to_json: u32
    /// Key used to assimilate thenables on resolution.
    export promise_then: u32
    /// Frequently queried handler trap names.
    export proxy_get: u32
    export proxy_set: u32
    export proxy_apply: u32
    /// The callable property read by RegExpExec (ECMA-262 22.2.7.1).
    export regexp_exec: u32
    /// Interned iterator key `next`.
    export iter_next: u32
    /// Interned iterator key `done`.
    export iter_done: u32
    /// Interned iterator key `value`.
    export iter_value: u32
    /// Interned iterator key `return`.
    export iter_return: u32
    /// The atom `message` (ECMA-262 20.5.6.1.1 step 3).
    export message: u32
    /// The atom `callee` (ECMA-262 10.4.4.7 step 20).
    export callee: u32
    /// The atom `name` (ECMA-262 10.2.9).
    export name: u32
    /// The atom `prototype` (ECMA-262 10.1.14 step 3).
    export prototype: u32
    /// The atom `constructor` (ECMA-262 10.2.5 MakeConstructor step 5.b).
    export constructor: u32
    /// The empty String, an anonymous function's `name` (ECMA-262 15.2.4 InstantiateOrdinaryFunctionExpression: "").
    export empty: u32
    /// The atoms `valueOf` and `toString` (ECMA-262 7.1.1.1 OrdinaryToPrimitive).
    export value_of: u32
    export to_string: u32
    /// The hints ToPrimitive passes to @@toPrimitive: `default`, `string`, `number` (7.1.1 step 1.b).
    export hint_default: u32
    export hint_string: u32
    export hint_number: u32
    /// The Strings ToString answers for `undefined`, `null`, `true` and `false` (7.1.19 steps 3 to 6).
    export undefined: u32
    export null: u32
    export true_: u32
    export false_: u32
    /// The symbol @@toPrimitive (its cage index), from the cluster's well-known symbols; 0 until the environment's
    /// maker sets it (InternNames cannot make a symbol).
    export to_primitive: u32
    /// The symbol @@hasInstance (13.10.2 step 2), as `to_primitive` is set.
    export has_instance: u32
    /// Well-known symbols (ECMA-262 6.1.5.1, Table 1), 0 until the environment's maker sets them.
    export iterator: u32
    export async_iterator: u32
    export to_string_tag: u32
    export species: u32
    export dispose: u32
    export async_dispose: u32
    export is_concat_spreadable: u32
    export match_: u32
    export match_all: u32
    export replace: u32
    export search: u32
    export split: u32
    export unscopables: u32
}

/// Interns the atoms of Names (T14).
export InternNames(s: mut string.StrHeap, atoms: &string.AtomTable): string.StrError!Names {
    length := try s.InternBytes(atoms, "length".AsBytes())
    byte_length := try s.InternBytes(atoms, "byteLength".AsBytes())
    byte_offset := try s.InternBytes(atoms, "byteOffset".AsBytes())
    buffer := try s.InternBytes(atoms, "buffer".AsBytes())
    proxy_get := try s.InternBytes(atoms, "get".AsBytes())
    proxy_set := try s.InternBytes(atoms, "set".AsBytes())
    proxy_apply := try s.InternBytes(atoms, "apply".AsBytes())
    promise_then := try s.InternBytes(atoms, "then".AsBytes())
    to_json := try s.InternBytes(atoms, "toJSON".AsBytes())
    regexp_exec := try s.InternBytes(atoms, "exec".AsBytes())
    iter_next := try s.InternBytes(atoms, "next".AsBytes())
    iter_done := try s.InternBytes(atoms, "done".AsBytes())
    iter_value := try s.InternBytes(atoms, "value".AsBytes())
    iter_return := try s.InternBytes(atoms, "return".AsBytes())
    message := try s.InternBytes(atoms, "message".AsBytes())
    callee := try s.InternBytes(atoms, "callee".AsBytes())
    name := try s.InternBytes(atoms, "name".AsBytes())
    prototype := try s.InternBytes(atoms, "prototype".AsBytes())
    constructor := try s.InternBytes(atoms, "constructor".AsBytes())
    empty := try s.InternBytes(atoms, "".AsBytes())
    value_of := try s.InternBytes(atoms, "valueOf".AsBytes())
    to_string := try s.InternBytes(atoms, "toString".AsBytes())
    hint_default := try s.InternBytes(atoms, "default".AsBytes())
    hint_string := try s.InternBytes(atoms, "string".AsBytes())
    hint_number := try s.InternBytes(atoms, "number".AsBytes())
    undefined := try s.InternBytes(atoms, "undefined".AsBytes())
    null := try s.InternBytes(atoms, "null".AsBytes())
    true_ := try s.InternBytes(atoms, "true".AsBytes())
    false_ := try s.InternBytes(atoms, "false".AsBytes())
    return Names(
        length: length,
        byte_length: byte_length,
        byte_offset: byte_offset,
        buffer: buffer,
        to_json: to_json,
        proxy_get: proxy_get,
        proxy_set: proxy_set,
        proxy_apply: proxy_apply,
        promise_then: promise_then,
        regexp_exec: regexp_exec,
        iter_next: iter_next,
        iter_done: iter_done,
        iter_value: iter_value,
        iter_return: iter_return,
        message: message,
        callee: callee,
        name: name,
        prototype: prototype,
        constructor: constructor,
        empty: empty,
        value_of: value_of,
        to_string: to_string,
        hint_default: hint_default,
        hint_string: hint_string,
        hint_number: hint_number,
        undefined: undefined,
        null: null,
        true_: true_,
        false_: false_,
        to_primitive: 0,
        has_instance: 0,
        iterator: 0,
        async_iterator: 0,
        to_string_tag: 0,
        species: 0,
        dispose: 0,
        async_dispose: 0,
        is_concat_spreadable: 0,
        match_: 0,
        match_all: 0,
        replace: 0,
        search: 0,
        split: 0,
        unscopables: 0,
    )
}

/// The agent's object world as the runtime's slow paths see it: the string heap, whose pieces the object heap view
/// shares (HeapOf), the old-space allocator objects come from, the shape space and the agent's shapes (S11, S12), the
/// atom table (T14), the current realm (CT12.1), the interned names, and `call`, the seam an accessor's getter and
/// setter are called through (PR2): `call(env, f, this, args)` returns `f`'s value word, or a sentinel with
/// `cx.pending` set. `Call` fills this seam in production; a test may put a stub callee there.
/// A path borrows the fields one by one (the heap view takes `s` and `old`, so `ss`, `agent` and `realm` stay
/// readable beside it).
/// Calls also require the agent's VM stack `vs`, where every call pushes its callee's frame,
/// (CT1), the cluster's code table `code`, Ray's entry `ray`, and the cluster's native functions `natives`. The
/// environment is the one owner of the VM stack and the code table while the agent runs: a call reads the table
/// through a shared reborrow, and ScriptEvaluation compiles into it through a short mutable one before the script's
/// frame is pushed, so no other borrow of either is live beside the environment.
/// OCT: the VM stack, code table and Ray's entry are fields here, not in `roots.Heap` alone, because a call must read
/// its callee's object, which only this environment reaches.
/// `pk` is the agent's poke token, given beside the agent's Cx by its views (`s`'s Cx
/// is the views' `CxMut`, `pk` their `AgentPoke`): every Heap the environment makes checks that the two pair and
/// polls the agent's own record. The token reaches nothing but the polls' reads; the builtins' poll is `TermPending`.
export view struct Env {
    export s: mut string.StrHeap
    export pk: trusted.AgentPoke
    /// The agent's one old-space cycle state, beside its one `s.old` allocator and its one private large
    /// allocator (`s.large`): a nursery collection's parts take all three (H5's Q1: the cycle is sound only when no
    /// other allocator places the agent's old cells). `octavian`'s `Cluster.Enter` makes each once per agent.
    export cycle: mut halo.OldCycle
    export ss: &shape.ShapeSpace
    export agent: ?&shape.AgentShapes
    export atoms: &string.AtomTable
    export realm: mut realm.Realm
    export names: Names
    export call: fn(mut Env, word.Value, word.Value, []word.Value): word.Value
    export vs: mut stack.VmStack
    export code: mut trusted.CodeTable
    export ray: ?RayEntry
    /// Installed tier hooks, copied before lending this Env to an entry.
    export tier: ?TierHooks
    /// Owned invocation budget for single-function JIT budget witnesses; ordinary environments leave this unset.
    export first_glint_budget: ?FirstGlintBudget
    export natives: NativeTable
    /// What the host's functions write (`print`, 06 section 3 at L1), which the host drains after each evaluation:
    /// no Io below the API layer (rule 8), so a native appends here and `octavian` writes it out.
    export out: mut List[u8]
    /// Dedicated per-agent embedder byte buffer, separate from `print` output (`out`): synchronous
    /// host callbacks append directly here and the embedder reads/resets it via `Inside.EmbedBuf`/`ClearEmbedBuf`.
    export embed_buf: mut List[u8]
    /// What `$262.evalScript` compiles with (18 1.3): the cluster's ScriptCode and the arena its parses live in; none
    /// in an environment that runs no host function that compiles (the runtime's tests).
    export script: ?HostScript
    /// The agent's scratch memory for natives: a native that needs temporary storage (a key list, a number's
    /// digits, a case map) takes its own arena from it for the call (`Sub`) and frees it before returning, so a
    /// native nested in script that a native called never frees its caller's.
    export scratch: &Arena
    /// The agent's microtask queue (jobs.mk), here so the collector's root source reaches its jobs.
    export jobs: mut JobQueue
    /// RT1's trusted remembered list: the root source's realm and trusted words that may name a nursery cell, which a
    /// nursery collection scans in place of those kinds.
    export trusted_rem: mut halo.TrustedRemembered
    /// The cluster's instance-type table, half of the collector's `halo.Layouts` (the shape space gives the other).
    export types: &trusted.InstanceTypeTable
    /// The checking bins' verifier, run after each collection at the safepoint (02 HV1: the cell walk's `forwarded`
    /// check, the generational check and the root census). A field, not a call, because the verifier and the checks
    /// record that selects it (`octavian.ChecksRecord`) are `octavian`'s, above the runtime. None in every shipping path:
    /// `octavian` sets it only under the `verify-heap` stress bit, which only the checking roots set; none in the tests'
    /// environments. The flag distinguishes a nursery collection from an old-space phase change alone.
    export after_collect: ?fn(mut Env, bool): void
    /// Proxy exotic internal method dispatch hooks (EX3); `none` in isolated tests without `builtins.proxy`.
    export proxy: ?ProxyHooks
    /// Host wall-clock and local time-zone hooks provided by `octavian` (zero-`Io` below API, `CS5`, `O07A`).
    export clock: ?ClockHooks
    /// Cluster-wide global symbol registry (`Symbol.for` / `Symbol.keyFor`, `SY2`, `O07A`).
    export symbol_reg: ?&symbol.SymbolRegistry
    /// Agent-private identity hash generator for symbols and objects.
    export hash_gen: ?&cell.AgentHashGen
    /// Agent-private pinned symbol allocator.
    export pinned_syms: ?mut halo.PinnedSymbolAllocator
    /// Per-realm xorshift128+ PRNG state backing `Math.random`.
    export random_state: RandomState
    /// Backing JS `globalThis` object word (`word.Undefined` in isolated tests until installed).
    export global_object: word.Value
    /// Exact shadow-stack GC root scope (`std.runtime.RootScope`); `none` in minimal tests.
    export root_scope: ?&stdrt.RootScope
    /// Interrupt poll hook table forwarded through `ray.Step` -> `rt.PollSlow`.
    export interrupt_hooks: trusted.InterruptHooks
    /// Optional host event-loop integration & AsyncContext hooks.
    export host_event_loop: ?HostEventLoopHooks
    /// Optional host ES module & CSP hooks.
    export module_hooks: ?HostModuleHooks
}

/// The table loan and exact function index bound by the single-function JIT budget entry owner.
export plain view struct FirstGlintBudget {
    export table: &trusted.TierBudgetTable
    export function_index: u32
}

/// The compile context a host function that evaluates a script reaches (ScriptEvaluation's `code` and `a`).
export plain view struct HostScript {
    export code: ScriptCode
    export a: &Arena
}

/// The object heap view over the agent's heap parts: what `oct_object`'s storage layer
/// takes (O1, AL7). It copies a handful of references; a path makes one.
export HeapOf(s: mut string.StrHeap): elements.ObjectHeap from s {
    return elements.ObjectHeap.New(s.c, s.tbl, s.pool, mut *s.bt, mut *s.chunks, mut *s.old, mut *s.nursery, mut *s.large, mut *s.bctx, mut *s.agent_cx, s.secret)
}

/// The key reader over real atoms and symbols, using the cluster secret `h` hashes with.
export KeysOf(h: &elements.ObjectHeap): prop.CellKeys {
    return prop.CellKeys(secret: h.Secret())
}

/// Calls `f` with `this` and `args` through the seam (CT9.1: a sentinel comes back with `cx.pending` set).
export CallFunction(env: mut Env, f: word.Value, this: word.Value, args: []word.Value): word.Value {
    call := env.call
    return call(env, f, this, args)
}

/// True iff the agent's integrity/OOM flag is set.
export HeapLost(env: &Env): bool {
    return halo.Flagged(&*env.s.agent_cx)
}

/// Returns `word.Term` when the agent has lost heap integrity / hit hard OOM, else `word.Exc`.
export FailSentinel(env: &Env): word.Value {
    return if halo.Flagged(&*env.s.agent_cx) { word.Term } else { word.Exc }
}

/// A storage failure a path cannot recover from (out of memory, or a cell the checks refuse): terminates cleanly when
/// the agent's integrity/hard-OOM flag is set, otherwise throws an internal Error, never panics (G1).
export Fault(env: mut Env, err: vm.Error): word.Value {
    _ = err
    if halo.Flagged(&*env.s.agent_cx) {
        return word.Term
    }
    return ThrowIn(env, ErrorKind.Internal, "Internal error")
}
