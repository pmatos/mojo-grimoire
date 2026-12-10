# A loop that replaces a field

```
def f(var w: W):    # W has fields a and b of type C
    var i = 0
    while i < 2:
        w.a = C(10 + i)
        print("it", w.a.id)
        i += 1
    print("end")
```

For `f(W(C(1), C(2)))` the compiler destroys `w.b` three times and each
new `w.a` twice: `drop 1`, `it 10`, `drop 10`, `drop 2`, `drop 10`,
`it 11`, `drop 11`, `drop 2`, `drop 11`, `drop 2`, `end`. The
specification destroys each value once: `drop 1`, `it 10`, `drop 10`,
`it 11`, `drop 11`, `drop 2`, `end`. Whether the compiler is wrong here,
as in the loop of D-0015, awaits a ruling
([#776](https://github.com/pmatos/mojo-grimoire/issues/776)).
