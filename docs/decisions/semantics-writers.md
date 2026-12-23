# Decision: writers

A [decision](semantics.md) of the semantics (#2056). The rules are in the
recorded programs of [writers](../../tests/sweep/writers/README.md) and
[writing](../../tests/sweep/writing/README.md).

## The type of `Some[Writer]`

A `write_to` is called with writers of different types: the line of `print`, the
counter that `String(x)` fills first, a `String`, a struct of the program. As a
generic function it would be copied for each of them. It isn't: a parameter that
takes any writer has one type of its own, `Writer[]`, a struct that has only
what `Writer` promises, and a place of any type that conforms to `Writer` may
be bound to it. What a write does is chosen as the program runs, by the value
in the writer's place.

The alternatives were a `String` for every writer, which the model had before,
and copies. The first accepted uses of `w` that Mojo rejects, and could not write
to a struct. The second needs a name for the types of the line and the counter
in the program that the checks read, and makes a copy of every `write_to` for
each. A function that has other type parameters, or two parameters of one
writer type, is copied as any generic function is.

## Three operations

How often a value is written depends on how the writer is known: `s.write(x)`
writes `x` once if `s` is a `String`, and twice if it is a writer of any type that
holds a `String`. So the types decide which of the operations `$String$write`,
`$String$writeAll` and `$String$writePart` a call is. The last one writes one value
once, for `x.write_to(w)` and for the parts of what the library writes.
