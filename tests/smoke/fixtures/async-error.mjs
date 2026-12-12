import "./async-error-child.mjs";
await 0;
throw new RangeError("async dependency");
