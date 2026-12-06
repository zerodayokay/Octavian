// Why: Generate the compiled realm intrinsic installer and native dispatch table from `builtins.table`.
// What: Compile-time `gen gens.EmitInstaller(...)` invocation producing `Layer`, `PropStart`, `Natives`, `InstallRealm`, `Install`, and `CheckInstall`.
// How: Invokes `gens.EmitInstaller` with `gens.InstallerFuel` against `realm.IntrinsicId`, `gens.Installer`, `gens.IntrinsicHeap`, and `runtime.NativeFn`.

import builtins.gens
import oct_object.realm
import runtime

gen gens.EmitInstaller(realm.IntrinsicId, gens.Installer, gens.IntrinsicHeap, runtime.NativeFn) fuel gens.InstallerFuel
