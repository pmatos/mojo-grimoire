import VersoManual
import MojoGrimoire.Parse.AssertSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The asserts of std.testing" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.assertText MojoGrimoire.Parse.spotText
*Rule: the place in the error of an assert.* The text of the error starts with `At`, the
place, and `AssertionError:`. The place is that of the call, or the one that `location=` gives,
unless that is `None`. A place that the program makes itself has its own name of
a file: with `location=SourceLocation(3, 4, "a.txt")` the text starts with `At a.txt:3:4: `.
The place is evaluated even when the assert holds.
:::

:::readable MojoGrimoire.Parse.assertParams MojoGrimoire.Parse.assertEqualSource
*Rule: `assert_equal(a, b)` and `assert_not_equal(a, b)`.* They evaluate
`a == b` once. When the result is not the one that the name says, they raise an
error whose text has both values, each made a `String` first and on a line of its own, and then the
message, when the call gives one that is not empty.
:::

:::readable MojoGrimoire.Parse.assertTrueSource
*Rule: `assert_true(x)` and `assert_false(x)`.* They test $`x` as a condition
does. The text of the error is the message, or without one says what the
condition was.
:::

:::readable MojoGrimoire.Parse.assertCloseSource
*Rule: `assert_almost_equal(a, b)`.* It holds when `isclose(a, b)` does, with
the same tolerances. The text of the error has the two numbers and the magnitude of their
difference.
:::

:::readable MojoGrimoire.Parse.assertSource
*Definition: the declarations of the asserts.* Each can raise, so a program
must handle the error or let it pass on. A message is evaluated even when the
assert holds. The text of each error starts with the place of the call in its
file. This semantics leaves the name of the file open: it writes `?.mojo` there, before the
line and the column (`placeAsserts`).
:::

```pins
MojoGrimoire.Parse.assertText 8710059017869414410

MojoGrimoire.Parse.spotText 12303384899987040267

MojoGrimoire.Parse.assertParams 9062982498770005227

MojoGrimoire.Parse.assertEqualSource 53876709554485674

MojoGrimoire.Parse.assertTrueSource 966331835103994335

MojoGrimoire.Parse.assertCloseSource 18305690971835027212

MojoGrimoire.Parse.assertSource 12295337944023672791
```
