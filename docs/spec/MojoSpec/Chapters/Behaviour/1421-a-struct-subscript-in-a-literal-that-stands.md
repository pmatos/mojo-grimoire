# A subscript assignment builds its literal in turn

```
var x = 1
var g = G([[[0]]])     # __getitem__ and __setitem__ of List[List[Int]]
g[0] = [[x], [bump(x)]]
print(g.q)
```

The compiler builds `[x]` before it calls `bump`, as in a declaration, and
prints `[[[1], [2]]]`. The specification builds the literal as an argument
of the setter, which reads `x` once every element is evaluated, and prints
`[[[2], [2]]]`
([#1421](https://github.com/pmatos/mojo-grimoire/issues/1421)).
