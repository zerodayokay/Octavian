// PR2/E9: the Dictionary store owns the pair and its getter across a moving collection.
var a = [];
Object.defineProperty(a, "0", {get:function(){ return 7; }});
print(a[0]);
