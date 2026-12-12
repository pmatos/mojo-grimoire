## References invalidated by a later operand

In `var q: List[List[Int]] = [[same(v[0])], grow(v)]`, `same` returns a
reference to its argument. The compiler rejects the program because
`grow` invalidates that reference before the nested literal reads it.
The specification accepts it
([#308](https://github.com/pmatos/mojo-grimoire/issues/308)).

The compiler also rejects `List[Array[Int, 1]]([[w[0]], bump(w)])`
when `bump` changes `w` before the nested literal reads `w[0]`.
The specification accepts it
([#759](https://github.com/pmatos/mojo-grimoire/issues/759)).
