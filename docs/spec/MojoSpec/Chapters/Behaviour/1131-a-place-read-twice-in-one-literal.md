# A place read twice in one literal

```
def main():
    var g = G(1)
    var w = W(5)        # W declares __getitem__ and __setitem__
    show([g.n, w[g.n]], bump_g(g))
    print("after")
```

The call to `bump_g` changes `g.n` to `2`. The literal reads it first
as an element and then as the getter's index. The compiler destroys
`g` as soon as the getter has its index, printing `bump 2`, `del 2`,
`getitem 2`, `2 5 2`, `after`. The specification keeps `g` alive until
the literal is built and prints `getitem 2` before `del 2`
([#1131](https://github.com/pmatos/mojo-grimoire/issues/1131)).
