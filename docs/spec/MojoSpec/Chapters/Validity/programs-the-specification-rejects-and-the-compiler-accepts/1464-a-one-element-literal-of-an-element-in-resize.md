## A one-element literal of an element in `resize`

`xs.resize(3, [xs[0]])` runs on the compiler, because the literal makes a
new `Int`. The specification rejects it, as if `xs[0]` itself were passed
([#1464](https://github.com/pmatos/mojo-grimoire/issues/1464)).
