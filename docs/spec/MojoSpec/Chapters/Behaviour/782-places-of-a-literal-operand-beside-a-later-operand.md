# Places of a literal operand beside a later operand

```
def main():
    var g = G(1)
    var w = W(5)        # W declares __getitem__ and __setitem__
    show([g.n], w[g.n])
    print("after")
```

The compiler keeps `g` alive until the literal is built: `del 1`,
`getitem 1`, `1 5`, `after`. The specification destroys `g` after the
getter and then reads it to build the literal, so the run gets stuck after
`del 1`, `getitem 1`. In `print([g.n], w[g.n])` the run ends, but the
compiler destroys `g` before the getter and the specification after it
([#782](https://github.com/pmatos/mojo-grimoire/issues/782)). The
specification also destroys a place before a literal that reads it is
built, and gets stuck, when the literal is in a getter's index, as in
`two(w[[g.n]], bump_g(g))`
([#783](https://github.com/pmatos/mojo-grimoire/issues/783)), and when it
is nested in a literal operand, as in `shown([[1], [g.n]], bump_g(g))`
([#308](https://github.com/pmatos/mojo-grimoire/issues/308)). In both the
compiler prints `bump 2`, `del 2` and then the call's output, which reads
`2`.
