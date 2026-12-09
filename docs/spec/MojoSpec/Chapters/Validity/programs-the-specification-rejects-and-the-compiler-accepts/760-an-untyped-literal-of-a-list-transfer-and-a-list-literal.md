## An untyped literal of a list transfer and a list literal

The compiler infers `List[List[Int]]` for `[b^, [b[0]]]`, with `b` a
`List[Int]`, and `print([b^, [b[0]]])` prints `[[1], [1]]`; the
specification rejects it as $`\mathsf{typeMismatch}`
([#760](https://github.com/pmatos/mojo-grimoire/issues/760)).
