import VersoManual
import MojoGrimoire.Parse.TestingSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Test suites and values held back" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.suiteParts MojoGrimoire.Parse.suiteSource
*Rule: a test suite.* A `TestSuite` holds tests in the order in which they were
added. A test is a function with no arguments and no result, which may raise,
and it may be added more than once.

`run()` consumes the suite. It calls each test that is not skipped, in order.
An error that leaves a test is kept, and the next test runs. When none failed
it prints the report, unless `quiet` is true, and otherwise it raises an error
whose text is the report. `generate_report()` runs the tests too, gives the
report as a value and leaves the suite as it was. With `skip_all` every test is
skipped, then and later. `abandon()` ends a suite that never runs. A suite does not die
by itself: a path on which neither of the two consumes it is a
`missingExplicitDestruction`.

Before the first test, the names that choose the tests are checked, and the
first thing that is wrong raises an error: a function that the program skips
and that is no test of the suite, and then the arguments of the suite. Those are the
arguments of the program, or the list that `cli_args=` gives, unless that is `None`: the name of a program, which is ignored, and `--only` or `--skip` with the
names of tests, or `--skip-all` alone. A test that the program skips stays
skipped, whatever the arguments say.
:::

:::readable MojoGrimoire.Parse.testResultSource MojoGrimoire.Parse.milliseconds MojoGrimoire.Parse.testReportSource MojoGrimoire.Parse.suiteReportSource
*Rule: the text of a report.* It has a line for each test with how it ended,
its time and its name, and under a failed test the text of its error, each line
indented. A last line counts the tests that passed, failed and were skipped.

A time is written in milliseconds with three digits after the point, from whole
microseconds, and is never less than `0.001`. How long a test takes is not a
matter of the language. This semantics lets each take one microsecond. The
path of the file stands as `?`, as in the error of an assert.
:::

:::readable MojoGrimoire.Parse.assertRaisesSource MojoGrimoire.Parse.placeParameters MojoGrimoire.Parse.raisedPlace MojoGrimoire.Parse.assertRaisesForm MojoGrimoire.Parse.errorForm MojoGrimoire.Parse.checkForm MojoGrimoire.Parse.typeForm MojoGrimoire.Parse.typedCheckForm
*Rule: a block that must raise.* Under `with assert_raises():` a block that
raises an error ends there, and the program goes on after the block. With
`contains=t` this holds only for an error whose text has $`t` in it, and any
other goes on as if there were no `with`. A block that ends in any other way
raises an error itself:

```
from std.testing import assert_raises

def main() raises:
    with assert_raises(contains="big"):
        raise Error("too big")
    print("next")
```

`assert_raises[E]()` ends only an error whose type is `E`, so `assert_raises[Error]()` ends none of another type.
`assert_raises(error=x)` ends one that is equal to `x` and has its type, and
`assert_raises(check=f)` one of the type of the argument of `f` for which `f` gives `True`. The last may name the type
too, `assert_raises[E](check=f)`. The error of a block that ends without one has the
place of the call of `assert_raises`, or the one that `location=` gives, unless that is `None`.
:::

:::readable MojoGrimoire.Parse.heldBackSource
*Rule: values held back.* `keep(x)` reads `x` and does nothing. `black_box(x)`
is a reference to `x`, and `black_box(take=v)` gives back the value of `v`.
`clobber_memory()` does nothing. A computation of compile time cannot run `keep` or
`black_box` (`withoutHeld`). They are there for programs that measure time,
which is no part of the meaning of a program.
:::

```pins

MojoGrimoire.Parse.placeParameters 5135797514840038831

MojoGrimoire.Parse.raisedPlace 16425966290097715774

MojoGrimoire.Parse.assertRaisesForm 3083074449747722036

MojoGrimoire.Parse.errorForm 12351350548617831773

MojoGrimoire.Parse.checkForm 3031338205781281319

MojoGrimoire.Parse.typeForm 16355318469125952630

MojoGrimoire.Parse.typedCheckForm 15866023761238462959

MojoGrimoire.Parse.suiteParts 5601041937604625569

MojoGrimoire.Parse.suiteSource 1730914212933075607

MojoGrimoire.Parse.testResultSource 12660168139354066812

MojoGrimoire.Parse.milliseconds 6094273036391441234

MojoGrimoire.Parse.testReportSource 5649052906780950777

MojoGrimoire.Parse.suiteReportSource 10928675666180868977

MojoGrimoire.Parse.assertRaisesSource 2368490552183239949

MojoGrimoire.Parse.heldBackSource 7374165906645178686
```
