// Capture two changing path segments, then test the negative case.
const route = /^\/shop\/([a-z]+)\/orders\/(\d+)(?:\?[^#]*)?$/;

function warmKernel(iteration) {
    const region = (iteration & 1) ? "east" : "west";
    const path = "/shop/" + region + "/orders/" + iteration + "?format=json";
    const m = route.exec(path);
    if (!m || m[1] !== region || +m[2] !== iteration || route.test(path + "#fragment"))
        throw new Error("route");
    return m[1].charCodeAt(0) + m[2].length;
}
