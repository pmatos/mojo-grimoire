import VersoManual
import MojoGrimoire.Parse.MatchTree
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of the tests" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.CaseRow MojoGrimoire.Parse.CaseRow.shared? MojoGrimoire.Parse.CaseRow.tested MojoGrimoire.Parse.nextCase MojoGrimoire.Parse.tried MojoGrimoire.Parse.neverRun
*Definition: trying a case.* A case runs its tests from left to right. Where
one fails, or its `if` clause does, the program goes on with the next case,
and what lives only in the case ends before that.
:::

:::readable MojoGrimoire.Parse.choiceName MojoGrimoire.Parse.addInferred MojoGrimoire.Parse.BodyScope.condition MojoGrimoire.Parse.BodyScope.runTest MojoGrimoire.Parse.BodyScope.runTests MojoGrimoire.Parse.BodyScope.runReads
*Rule: running a test.* The condition of a test is an expression over the
subject, evaluated when its turn comes, with the calls that it makes. For
`p | q`, the tests of `q` run only when one of `p` failed. What a case has read ends
when the program goes on with the next case, the last value read first.
:::

:::readable MojoGrimoire.Parse.TestKey.alike MojoGrimoire.Parse.caseQuestion MojoGrimoire.Parse.BodyScope.caseTree
*Rule: shared tests.* The cases are tried in order. Neighbouring cases whose
next test asks for a case of the same part share it, and so do those whose
next test compares the same part with a literal. The question is then asked
once for each case or literal:

- where it holds, only the cases that ask for that one go on, each with its
  next test;
- where it fails, the next one is asked;
- when none of the cases that share the question matches, the program goes on
  with the case after them, which starts anew.

So the cases `(1, 2)`, `(3, _)` and `(1, 4)` compare the first element with 1
once. If that holds they compare the second with 2 and then with 4, and never
the first with 3. When the cases together cover the type, the last question is
not needed: the subject is used for it, but it decides nothing.
:::

:::readable MojoGrimoire.Parse.BodyScope.checkTests
*Rule: which error of a test comes first.* Tests that are chosen from together, as the numbers of several cases,
are checked together, before the statements that they lead to. The tests of a text are checked one by one, each
before its case:

```
match n:
    case 1: print(nosuch)
    case "a": pass          # typeMismatch comes first
```
:::

```pins
MojoGrimoire.Parse.CaseRow 6968398094176667292

MojoGrimoire.Parse.CaseRow.shared? 5060817551289552923

MojoGrimoire.Parse.CaseRow.tested 16396791816211512230

MojoGrimoire.Parse.nextCase 10130377321450266546

MojoGrimoire.Parse.tried 16606752398089768793

MojoGrimoire.Parse.neverRun 4274075162263519212

MojoGrimoire.Parse.choiceName 4665832760217176705

MojoGrimoire.Parse.addInferred 9903042251224841777

MojoGrimoire.Parse.BodyScope.condition 1633700483457192428

MojoGrimoire.Parse.BodyScope.runTest 17157394656286574354

MojoGrimoire.Parse.BodyScope.runTests 4454275400244927801

MojoGrimoire.Parse.TestKey.alike 5373820648801380098

MojoGrimoire.Parse.caseQuestion 1209624231906061674

MojoGrimoire.Parse.BodyScope.caseTree 15363654028558119108

MojoGrimoire.Parse.BodyScope.runReads 15358071692546711877

MojoGrimoire.Parse.BodyScope.checkTests 13969173843226917789
```
