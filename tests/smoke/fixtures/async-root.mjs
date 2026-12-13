import {value} from "./async-leaf.mjs";
export function record(name) { globalThis.steps.push(name); }
record("root-start");
await 1;
export const answer = value + 1;
record("root-end");
