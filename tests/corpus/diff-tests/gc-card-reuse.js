// BR6: reclaimed carded storage, run with --nursery=8 to exercise OS1 and nursery relocation.
var keep = [];
for (var i = 0; i < 42000; i++) {
    keep[i] = { value: i };
}
print(keep[41999].value);
