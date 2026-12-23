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
error whose text has both values, each on a line of its own, and then the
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

MojoGrimoire.Parse.assertParams 16509634111813964990

MojoGrimoire.Parse.assertEqualSource 12791923344022527847

MojoGrimoire.Parse.assertTrueSource 12527412548002533038

MojoGrimoire.Parse.assertCloseSource 2790074553780559192

MojoGrimoire.Parse.assertSource 14387418587174920879
```
