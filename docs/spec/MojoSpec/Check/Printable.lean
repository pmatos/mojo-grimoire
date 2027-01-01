import VersoManual
import MojoGrimoire.Check.Printable
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Printable types" =>

:::moduleDocs
:::

Which types `print` and `String` can write, nested lists and arrays included.

:::readable MojoGrimoire.Check.printable MojoGrimoire.Check.heldPrintable
*Definition: printable types.* A value that `print` or `String` can write is a
number but a `Float4_e2m1fn`, a $`\mathsf{Bool}`, a `String`, an `Error`, the value of a type
parameter bound by `Writable`, or a list or an array of values that
`print` can write, nested ones and structs included. An element that
is `Writable` only by an extension does not count (`heldPrintable`). A quoted literal is written as
its text. A user declaration named `Error` does not acquire the built-in
type's ability to print. A handler still receives the built-in type.
A value of a struct can be written when the struct declares `Writable`,
itself or through a trait. A field that cannot be written is an error only
where its struct is written. Declaring `write_to` without `Writable` is not
enough: `print` of such a value is `notPrintable`. A tuple can be written
when all of its elements can.
A view can be written when its elements can. A pointer can always be written,
but its text is outside the subset.
:::

:::readable MojoGrimoire.Check.writtenStructs MojoGrimoire.Check.writesUncopyable
*Definition: what writes a value.* A struct is written by its writer. A
list or an array is written by a loop over its elements, which calls the
writer of each. The loop over a list needs elements that can be copied,
though it copies none. The loop over an array does not.
:::

:::readable MojoGrimoire.Check.writePart MojoGrimoire.Check.writeAll MojoGrimoire.Check.writeParts
*Definition: writes that no program names.* What the library writes for a value
that has parts, it writes part by part, each once. A write to a writer of any type
has a name of its own, since it counts even a single value.
:::

:::readable MojoGrimoire.Check.ownWriter? MojoGrimoire.Check.suppliedRepr MojoGrimoire.Check.writesItself MojoGrimoire.Check.writeMethod
*Definition: a struct that writes itself.* A struct writes itself with
its own `def write_to(self, mut w: Some[Writer])`, which gives its text
to `w` with `w.write(…)`. The names of the two parameters are free. A `write_to` that raises, gives a value or takes
`w` otherwise, by its name alone for one, does not fit `Writable`'s: the struct is then written as
`Writable`'s default writes it, with no error. `print` and `String` call
each struct's writer, a method of its own that is either.
:::

:::readable MojoGrimoire.Check.unresolvedPrint
A bound List method such as `xs.index` also leaves the pack unresolved,
giving `typeMismatch` in `print(xs.index)`.
An empty literal in an argument of `print` needs a type. With no type
from the first element, `print([])` and `print([[], [1]])` leave the
argument pack unresolved. In `print([[1], []])` the empty array cannot
have the required length of one. All three give `typeMismatch`.
An empty literal that takes a list type is valid. One that takes
`Int` fails its length constraint at instantiation. In
`print([True, [1, []]])`, the inner literal supplies arguments to a
`Bool` initializer and gives `noMatchingInit`. An unresolved argument
in the same call takes precedence over that initializer and over copies.
:::

```pins
MojoGrimoire.Check.writePart 10225043305274403070

MojoGrimoire.Check.writeAll 3458104213180847080

MojoGrimoire.Check.writeParts 13014391118409234583

MojoGrimoire.Check.unresolvedPrint 13855472730127885571

MojoGrimoire.Check.printable 11959962396629291049

MojoGrimoire.Check.writesItself 8404530393257109918

MojoGrimoire.Check.writeMethod 6687767035384021591

MojoGrimoire.Check.writtenStructs 14487148817243995742

MojoGrimoire.Check.writesUncopyable 12494931878482322875

MojoGrimoire.Check.ownWriter? 3366014636403671712

MojoGrimoire.Check.suppliedRepr 15509243409238464980

MojoGrimoire.Check.heldPrintable 11469604300104609024

```
