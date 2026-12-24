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

## The operations that write

How often a value is written depends on how the writer is known: `s.write(x)`
writes `x` once if `s` is a `String`, and twice if it is a writer of any type that
holds a `String`. So the types decide which of the operations `$String$write`,
`$String$writeAll` and `$String$writePart` a call is. The last one writes one value
once, for `x.write_to(w)` and for the parts of what the library writes. Three
more serve only the library's own text: `$String$writeRepr` writes a number or a
text as `repr` does, and `$String$writeOpen` and `$String$writeClose` stand around
the elements of a list.

## A `String` that is none for a while

Two rules say that a value is not written twice though its text ends in a
`String`: within the elements of a list, and once the text is longer than 23
bytes. In Mojo another writer then stands between. The model has no such
writer: the value in the place of the `String` becomes a buffer with the same
text (`Interp.openWriter`), and a `String` again at the end. So the place stays
the one that the program named, and the counting looks only at what it holds.

The 23 bytes are a fact of how a `String` is stored, and the rule reads
differently for a program: with a short text a `print` in a nested `write_to`
comes out more often. It is modelled because it is seen, and the probes
`h_*` of [writing](../../tests/sweep/writing/README.md) fix the number.

## `repr` as a function of the program

`repr(x)`, `x.write_repr_to(w)` and `{!r}` in `format` all call one function for
the type of `x`, `write_repr`, written in Mojo and declared in the program once
for each type (`Parse.reprWriterSource`). The template of `format` may be known
only when the program runs, so a program has the function for every argument of
`format` that is a struct, a list or an array. A type with no name in the model
has none, and a run that needs it ends outside the subset.

## A field that cannot be written or hashed

A struct may declare `Writable` or `Hashable` with a field that lacks the trait.
Mojo makes the missing method only where a function that the program runs needs
it, and reports the field there, after every other check. The model declares the
method all the same. In place of the use of that field stands a call of
`$lacks$Writable` or `$lacks$Hashable`, which types as a call that gives
nothing, and which the check of the functions that run rejects as
`violatedConstraint` (`Core.lacking`). So nothing has to know in advance which
of a program's structs are written.
