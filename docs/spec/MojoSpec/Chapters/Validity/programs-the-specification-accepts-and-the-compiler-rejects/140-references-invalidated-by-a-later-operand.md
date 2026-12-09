## References invalidated by a later operand

The compiler reads the first element of a bare literal only once the
later operands are evaluated, and rejects `[sel(xs[0], y), grow(xs)]`
where `grow` appends to `xs`; the specification accepts it
([#140](https://github.com/pmatos/mojo-grimoire/issues/140)). It reads
a call that returns a reference inside a nested literal late too, and
rejects `var q: List[List[Int]] = [[same(v[0])], grow(v)]`, where `same`
returns a reference to its argument; the specification accepts it
([#308](https://github.com/pmatos/mojo-grimoire/issues/308)). So it
does for the nested literal of `List[u]([...])`, and rejects
`List[Array[Int, 1]]([[w[0]], bump(w)])` where `bump` changes `w`; the
specification accepts it
([#759](https://github.com/pmatos/mojo-grimoire/issues/759)).
