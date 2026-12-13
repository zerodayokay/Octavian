import {record} from "./async-root.mjs";
record("leaf-start");
await globalThis.gate;
$262.gc();
export const value = 41;
record("leaf-end");
