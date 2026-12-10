## A replaced field that dies inside a value assigned whole on another path

```
def f(k: Int):
    var q = Q(P(C(1), C(2)), C(3))    # q.p has fields r and s
    print("go", q.p.r.id)
    q.p.r = C(10)
    if k > 0:
        q.p = P(C(20), C(21))
    print("c", q.c.id)
    q.p.r = C(30)
    usep(q.p)
```

The compiler rejects the program: the value `C(10)` of `q.p.r` dies at
its last use, out of the middle of `q.p`, which the other path assigns
whole ("destroyed out of the middle of a value"). The specification
accepts it
([#800](https://github.com/pmatos/mojo-grimoire/issues/800)).
