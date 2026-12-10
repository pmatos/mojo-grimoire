# A field moved out before nested loops that only the inner loop refills (D-0021, provisional)

```
    # W holds two C, a and b; C prints `drop` and its id when destroyed;
    # take(var c: C) prints `took` and c's id and returns C(c.id + 1)
    var w = W(C(1), C(2))
    var t = take(w.a^)
    var i = 0
    while i < 2:
        var j = 0
        while j < 2:
            w.a = C(620 + j)
            j += 1
        i += 1
    w.a = C(699)
    print("after", w.a.id, t.id)
```

The compiler rejects the move: "value 'w.a' cannot be consumed, because
'w' is used later". The field is stored again before any read of it or
of `w`, and the compiler accepts the same program with one loop, with the
inner loop under an `if`, and with a whole variable in place of the
field. The specification accepts it and destroys each value once:
`took 1`, `drop 1`, `drop 620`, `drop 621`, `drop 620`, `drop 621`,
`after 699 2`, `drop 2`, `drop 699`, `drop 2`
([#861](https://github.com/pmatos/mojo-grimoire/issues/861)).
