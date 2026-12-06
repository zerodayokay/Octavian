// Why: stack limits, serialization bounds, and cluster waiter sizing need one shared set of target constants.
// What: Layer, NativeStackReserveBytes, RecursionReserveBytes, VmLimitReserveBytes, VmCommitBlockBytes, DefaultJsDepthLimit, SerializePublicRefThresholdBytes, DeserializeMaxAllocPerByte, and WaiterTableBucketCount.
// How: constants start as conservative targets or empirically bounded caps (such as page-aligned VM commit blocks and power-of-two per-byte deserialization headroom).

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1
}

/// Native stack, in bytes, kept free below `cx.stack_limit`: `stack_limit` is `runtime.StackBounds().lo` plus this,
/// set once at agent start. Keeps a 64 KiB floor below the deepest shim-plus-runtime native call chain.
export const NativeStackReserveBytes: u64 = 64 << 10

/// The bytes a recursive runtime function asks the stack check to keep free above `stack_limit` for its own frames
/// when it has no tighter figure.
export const RecursionReserveBytes: u64 = 16 << 10

/// The VM stack's reserve: `vm_limit` is its committed end minus this, leaving room for a frame-push
/// slow path and a native marker above the last frame.
export const VmLimitReserveBytes: u64 = 4 << 10

/// The block the frame-push slow path commits when a push does not fit under `vm_limit`.
export const VmCommitBlockBytes: u64 = 64 << 10

/// The JavaScript call depth budget an agent starts with when its embedder sets none.
export const DefaultJsDepthLimit: u32 = 10_000

/// Byte-size threshold above which `StructuredSerialize` prefers publishing immutable strings and BigInts
/// into cluster-public space via `TagPublicRef`.
export const SerializePublicRefThresholdBytes: u64 = 4096

/// Maximum heap allocation multiple per input byte permitted for `StructuredDeserializeBytes`.
/// Measured worst-case allocation ratio over the deserialize fuzz corpus is in (16, 32] B/byte;
/// set to `next_pow2(2 * ceil(measured_max)) = 64`.
export const DeserializeMaxAllocPerByte: u64 = 64

/// Default hash bucket count for the cluster-shared `WaiterTable`.
/// May be raised from 1024 to 4096 if p99 bucket chain length exceeds 4 under contention.
export const WaiterTableBucketCount: int = 1024
