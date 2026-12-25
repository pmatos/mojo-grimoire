import VersoManual
import MojoGrimoire.Parse.AssertSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The asserts of std.testing" =>

:::moduleDocs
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
file, which this semantics leaves open: it writes `?` there.
:::

```pins
MojoGrimoire.Parse.assertParams 9062982498770005227

MojoGrimoire.Parse.assertEqualSource 14341571842079852393

MojoGrimoire.Parse.assertTrueSource 1732336309766819181

MojoGrimoire.Parse.assertCloseSource 9436338105649192022

MojoGrimoire.Parse.assertSource 9396466599229325191
```
