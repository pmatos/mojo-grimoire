import VersoManual
import MojoGrimoire.Parse.SuiteTokens
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The functions of a test suite" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.discovered MojoGrimoire.Parse.Discovered MojoGrimoire.Parse.tupleNames MojoGrimoire.Parse.constantTokens
*Definition: the functions in brackets.* `discover_tests` takes a tuple of
functions. `__functions_in_module()` is the tuple of every function at the top
level of the file, in the order of the file, but `main`. A tuple may also be
written out, or be the value of a `comptime` constant of the file.
:::

:::readable MojoGrimoire.Parse.discoverSource MojoGrimoire.Parse.isTest
*Rule: finding tests.* `TestSuite.discover_tests[fs]()` gives a suite with
those of the functions whose names start with `test_`, in the order of the
tuple. Each must have the exact form `def f() raises`. The first that takes an
argument, gives a result, has parameters in brackets, shares its name with
another function, does not raise, or raises a type of its own, makes the call raise an error, and there
is no suite:

```
from std.testing import TestSuite

def test_sum() raises:
    print(1 + 2)

def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run(quiet=True)
```

This program prints `3`.
:::

:::readable MojoGrimoire.Parse.testName
*Rule: the name of a test.* A report names a test as the program does where it
adds it, without a type before the name and without brackets after it. A
function skipped by `skip[f]()` is every test of that name.
:::

:::readable MojoGrimoire.Parse.functionTuple MojoGrimoire.Parse.rewriteSuites MojoGrimoire.Parse.suiteTokens MojoGrimoire.Parse.discoveries MojoGrimoire.Parse.discoverText MojoGrimoire.Parse.withoutTestLists
*Definition: reading a use of a suite.* The names are taken from the text of
the program, and the name of the method holds them:
`discover_tests[(test_a, test_b)]` is one name. A suite of every function of the
file that one of those functions makes would hold that function too. There is none, and
a program that reaches such a call is a `violatedConstraint`. Anywhere else
`__functions_in_module()` is the tuple of the functions, like one that is written out.
:::

:::readable MojoGrimoire.Parse.discoverName MojoGrimoire.Parse.discoveredLists MojoGrimoire.Parse.bindDiscovery
*Definition: one method for each tuple.* `TestSuite` has a method for each
tuple of functions in the file, however often the file uses it. A call of `discover_tests` calls the method of its tuple.
:::

:::readable MojoGrimoire.Parse.raisesForm
*Definition: the forms of `assert_raises`.* The brackets and the first argument tell
the form: with `error=`, with `check=` or with a type in brackets it is a type of its own.
:::

:::readable MojoGrimoire.Parse.topFunctions MojoGrimoire.Parse.inMain MojoGrimoire.Parse.insideOther
*Definition: the function of a line.* A line belongs to the last function at the
top level of the file that starts on it or before it. An indented line after a
function stands inside it.
:::

:::readable MojoGrimoire.Parse.helperSources
*Definition: the declarations that a file gets.* A file that imports one of
these names has its declaration after its own. The types of a report come with
`TestSuite`. A type that the program declares under one of their names is
another type. A suite takes `location=` in a file that imports `source_location` or its type,
and `assert_raises` in any file.
:::

```pins

MojoGrimoire.Parse.functionTuple 17219091251776603008

MojoGrimoire.Parse.raisesForm 3126627194479239707

MojoGrimoire.Parse.insideOther 14753375766824771313

MojoGrimoire.Parse.discovered 12118075031514056555

MojoGrimoire.Parse.Discovered 15722662519259010690

MojoGrimoire.Parse.tupleNames 4784530670214075139

MojoGrimoire.Parse.constantTokens 17152035027294265216

MojoGrimoire.Parse.discoverSource 7730913390507492609

MojoGrimoire.Parse.isTest 16455347305046239526

MojoGrimoire.Parse.testName 11373900202309428001

MojoGrimoire.Parse.rewriteSuites 9821440584743962347

MojoGrimoire.Parse.suiteTokens 10556036809115216681

MojoGrimoire.Parse.discoveries 13349128079679842789

MojoGrimoire.Parse.discoverText 16425440366121622444

MojoGrimoire.Parse.withoutTestLists 4690899003317742251

MojoGrimoire.Parse.discoverName 8093819443009485050

MojoGrimoire.Parse.discoveredLists 117249866750399123

MojoGrimoire.Parse.bindDiscovery 10465932487731104142

MojoGrimoire.Parse.topFunctions 2883272550050993021

MojoGrimoire.Parse.inMain 11891670755917100438

MojoGrimoire.Parse.helperSources 12869836614824700389
```
