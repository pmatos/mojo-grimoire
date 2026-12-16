# An index with a getter in an augmented assignment

```
def main():
    var m = M(0)        # m[0] adds 1 to m.n and returns it
    var xs = [10, 20, 30]
    xs[m[0] - 1] += m[0]
    print(xs)
```

The compiler evaluates the index once, before the value, and prints
`[12, 20, 30]`. The specification prints `[23, 20, 30]`
([#1538](https://github.com/pmatos/mojo-grimoire/issues/1538)).
