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
another function, or does not raise, makes the call raise an error, and there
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

:::readable MojoGrimoire.Parse.rewriteSuites MojoGrimoire.Parse.suiteTokens MojoGrimoire.Parse.discoveries MojoGrimoire.Parse.discoverText MojoGrimoire.Parse.withoutTestLists
*Definition: reading a use of a suite.* The names are taken from the text of
the program, and the name of the method holds them:
`discover_tests[(test_a, test_b)]` is one name. A suite is found in `main` only: a suite of every function of the
file that one of those functions makes would hold that function too. A tuple of
functions has no other use here than in `discover_tests`.
:::

:::readable MojoGrimoire.Parse.discoverName MojoGrimoire.Parse.discoveredLists MojoGrimoire.Parse.bindDiscovery
*Definition: one method for each tuple.* `TestSuite` has a method for each
tuple of functions in the file, however often the file uses it, and a second one that
takes `cli_args`. A call of `discover_tests` calls the method of its tuple.
:::

:::readable MojoGrimoire.Parse.topFunctions MojoGrimoire.Parse.inMain
*Definition: the function of a line.* A line belongs to the last function at the
top level of the file that starts on it or before it.
:::

:::readable MojoGrimoire.Parse.helperSources
*Definition: the declarations that a file gets.* A file that imports one of
these names has its declaration after its own. The types of a report come with
`TestSuite`. A type that the program declares under one of their names is
another type.
:::

```pins

MojoGrimoire.Parse.discovered 12118075031514056555

MojoGrimoire.Parse.Discovered 15722662519259010690

MojoGrimoire.Parse.tupleNames 4784530670214075139

MojoGrimoire.Parse.constantTokens 17152035027294265216

MojoGrimoire.Parse.discoverSource 10796812246045846294

MojoGrimoire.Parse.isTest 2485628692761377208

MojoGrimoire.Parse.testName 11373900202309428001

MojoGrimoire.Parse.rewriteSuites 6021594470512682510

MojoGrimoire.Parse.suiteTokens 4859851794637129625

MojoGrimoire.Parse.discoveries 13349128079679842789

MojoGrimoire.Parse.discoverText 16425440366121622444

MojoGrimoire.Parse.withoutTestLists 6944341536624067296

MojoGrimoire.Parse.discoverName 5928039383738728687

MojoGrimoire.Parse.discoveredLists 117249866750399123

MojoGrimoire.Parse.bindDiscovery 7022778012740625338

MojoGrimoire.Parse.topFunctions 2883272550050993021

MojoGrimoire.Parse.inMain 11891670755917100438

MojoGrimoire.Parse.helperSources 5835226939368321929
```
