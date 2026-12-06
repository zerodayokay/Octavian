// Why: Declares the native descriptor table for `SuppressedError`, `DisposableStack`, `AsyncDisposableStack`, and the internal disposal continuation native.
// What: `NativeHolder`, `Native`, `Natives`.
// How: Maps each intrinsic holder, JS property name, spec `length`, `runtime.NativeFn`, and polling flag for realm installation.

import runtime

/// Target intrinsic holder for a Dispose family builtin row.
export enum NativeHolder {
    /// `%SuppressedError%` constructor.
    SuppressedError
    /// `%SuppressedError.prototype%`.
    SuppressedErrorProto
    /// `%DisposableStack%` constructor.
    DisposableStack
    /// `%DisposableStack.prototype%`.
    DisposableStackProto
    /// `%AsyncDisposableStack%` constructor.
    AsyncDisposableStack
    /// `%AsyncDisposableStack.prototype%`.
    AsyncDisposableStackProto
    /// Shared internal native for `adopt` closures, sync-to-async wrappers, and async disposal continuations.
    DisposeInternal
}

/// One builtin of the Dispose family: property `name` of intrinsic `holder`, `length`, `call`, and `polls`.
export struct Native {
    export holder: NativeHolder
    export name: str
    export length: u8
    export call: runtime.NativeFn
    export polls: bool
}

/// A method of `%DisposableStack.prototype%`.
SyncProto(name: str, length: u8, call: runtime.NativeFn, polls: bool): Native {
    return Native(holder: NativeHolder.DisposableStackProto, name: name, length: length, call: call, polls: polls)
}

/// A method of `%AsyncDisposableStack.prototype%`.
AsyncProto(name: str, length: u8, call: runtime.NativeFn, polls: bool): Native {
    return Native(holder: NativeHolder.AsyncDisposableStackProto, name: name, length: length, call: call, polls: polls)
}

/// All `SuppressedError`, `DisposableStack`, `AsyncDisposableStack`, and internal closure natives.
export const Natives: []Native = [
    Native(holder: NativeHolder.SuppressedError, name: "SuppressedError", length: 3, call: SuppressedErrorNative, polls: false),
    Native(holder: NativeHolder.DisposableStack, name: "DisposableStack", length: 0, call: DisposableStackConstructor, polls: false),
    SyncProto("adopt", 2, DisposableStackProtoAdopt, false),
    SyncProto("defer", 1, DisposableStackProtoDefer, false),
    SyncProto("dispose", 0, DisposableStackProtoDispose, true),
    SyncProto("get disposed", 0, DisposableStackProtoDisposedGet, false),
    SyncProto("move", 0, DisposableStackProtoMove, false),
    SyncProto("use", 1, DisposableStackProtoUse, false),
    SyncProto("[Symbol.dispose]", 0, DisposableStackProtoDispose, true),
    Native(holder: NativeHolder.AsyncDisposableStack, name: "AsyncDisposableStack", length: 0, call: AsyncDisposableStackConstructor, polls: false),
    AsyncProto("adopt", 2, AsyncDisposableStackProtoAdopt, false),
    AsyncProto("defer", 1, AsyncDisposableStackProtoDefer, false),
    AsyncProto("disposeAsync", 0, AsyncDisposableStackProtoDisposeAsync, true),
    AsyncProto("get disposed", 0, AsyncDisposableStackProtoDisposedGet, false),
    AsyncProto("move", 0, AsyncDisposableStackProtoMove, false),
    AsyncProto("use", 1, AsyncDisposableStackProtoUse, false),
    AsyncProto("[Symbol.asyncDispose]", 0, AsyncDisposableStackProtoDisposeAsync, true),
    Native(holder: NativeHolder.DisposeInternal, name: "", length: 0, call: DisposeInternalNative, polls: false),
]
