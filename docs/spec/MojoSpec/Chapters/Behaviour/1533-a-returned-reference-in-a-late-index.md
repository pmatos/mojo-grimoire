# A returned reference in the index of a subscript read late

```
def main():
    var g = G(1)
    var w = W(5)        # W declares __getitem__ and __setitem__
    print(w[fld(g)], bump(g))   # fld returns a reference to g.n
```

The compiler reads `g.n` through the reference when it calls the getter,
after `bump` has changed it, and prints `7 2`. The specification destroys
`g` after `bump`, its last use, and is stuck when the getter reads the
reference ([#1533](https://github.com/pmatos/mojo-grimoire/issues/1533)).
