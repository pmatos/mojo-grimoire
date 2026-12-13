## References invalidated by a later operand

In `var q: List[List[Int]] = [[same(v[0])], grow(v)]`, `same` returns a
reference to its argument. The compiler rejects the program because
`grow` invalidates that reference before the nested literal reads it.
The specification accepts it
([#308](https://github.com/pmatos/mojo-grimoire/issues/308)).
