// Why: Relative and absolute spellings must refer to the same module.
// What: An absolute file URL, percent encoding, an astral path and invalid imports.
// How: Import a typed dependency twice and compare the live object identities.
// expect-exit: 0
// expect-stdout: module urls ok
import {name, marker} from "./fixtures/price #50% 🍎.mts";
const self = import.meta.url;
if (!self.startsWith("file:///") || self.includes("/./") ||
    !self.endsWith("/tests/smoke/module_urls.mjs")) throw Error(self);
if (!name.endsWith("/fixtures/price%20%2350%25%20%F0%9F%8D%8E.mts")) throw Error(name);
const loaded = await import(name);
if (loaded.marker !== marker || loaded.name !== name) throw Error("duplicate module");
for (const bad of ["file:///a%2fb", "file:///ab%00c", "file:///a%GG", "file:///a#b", "./bad\0file"]) {
    let failed = false;
    try { await import(bad); }
    catch (error) { failed = error instanceof SyntaxError && error.message.startsWith("Invalid "); }
    if (!failed) throw Error("accepted invalid path");
}
print("module urls ok");
