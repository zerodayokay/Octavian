// Why: A router may compile hundreds of patterns and keep all of them hot.
// What: Compile a separate grouped expression for every tenant, then reuse it.
// How: Check both capture groups and reject paths for the wrong tenant.
const routes = [];
const tenants = 240;
const rounds = 48;
const actions = "(list|refresh|start|create|update|suspend|resume|stop|read|write)";
for (let i = 0; i < tenants; ++i) {
    const head = "^/v[1-9]/tenant-" + i + "/(?:users|teams|tickets|orders)/";
    routes.push(new RegExp(head + "([0-9]+)/" + actions + "(?:\\?[^#]*)?$"));
}
let sum = 0;
for (let i = 0; i < rounds; ++i) {
    for (let j = 0; j < tenants; ++j) {
        const input = "/v3/tenant-" + j + "/orders/125/update?since=15";
        const match = routes[j].exec(input);
        if (!match || match[1] !== "125" || match[2] !== "update") throw new Error("route");
        if (routes[(j + 1) % tenants].test(input)) throw new Error("wrong tenant");
        sum += match[1].length + match[2].length;
    }
}
if (sum !== tenants * rounds * 9) throw new Error("sum");
print(sum);
