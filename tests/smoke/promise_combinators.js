// Smoke (L3-RT1b): iterable Promise.all, Promise.allSettled, Promise.any, and Promise.race.
// expect-exit: 0
// expect-stdout: all 1,2,3
// expect-stdout: settled fulfilled:10 rejected:err
// expect-stdout: any ok
// expect-stdout: race first
var outAll = "";
var outSettled = "";
var outAny = "";
var outRace = "";

Promise.all([Promise.resolve(1), 2, Promise.resolve(3)]).then(function (v) {
    outAll = v.join(",");
});
Promise.allSettled(new Set([Promise.resolve(10), Promise.reject("err")])).then(function (r) {
    outSettled = r[0].status + ":" + r[0].value + " " + r[1].status + ":" + r[1].reason;
});
Promise.any([Promise.reject("a"), Promise.resolve("ok"), Promise.reject("b")]).then(function (v) {
    outAny = v;
});
Promise.race([Promise.resolve("first"), Promise.resolve("second")]).then(function (v) {
    outRace = v;
});

Promise.resolve().then(function () {
    Promise.resolve().then(function () {
        print("all", outAll);
        print("settled", outSettled);
        print("any", outAny);
        print("race", outRace);
    });
});
