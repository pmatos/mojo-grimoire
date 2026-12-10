# A field moved out on one branch only

```
def f(k: Int):
    var w = W(C(1), C(2))
    print("go", w.a.id)
    if k > 0:
        var t = w.a^
        print("moved", t.id)
    else:
        print("kept")
    w.a = C(10)
```

For `f(0)` the compiler destroys the old `w.a` at the start of the `else`
branch, after its last use on that path: `go 1`, `drop 1`, `kept`. The
specification destroys it when the new value is stored: `go 1`, `kept`,
`drop 1` ([#798](https://github.com/pmatos/mojo-grimoire/issues/798)).
