globalThis.selfError = import("./module-self-throw.mjs").then(() => null, error => error);
throw new TypeError("self import");
