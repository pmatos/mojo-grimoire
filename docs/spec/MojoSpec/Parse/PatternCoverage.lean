import VersoManual
import MojoGrimoire.Parse.PatternCoverage
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When the cases cover a type" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.CaseValue MojoGrimoire.Parse.coverageLimit MojoGrimoire.Parse.caseValues? MojoGrimoire.Parse.Matched.covers MojoGrimoire.Parse.Matched.coversAll MojoGrimoire.Parse.covered
*Rule: coverage.* The cases before cover a type when one of them matches every
value, or when the type has finitely many combinations of cases and each is
matched by one of them. `Bool`, an `enum`, a `union` and `Optional` have their
cases as combinations, and a tuple or a struct of such types the combinations
of its parts, up to 1024. A case that looks further into what a case holds
covers nothing, and `NoneType` has no combinations: `.some(True)` and `.some(False)` together leave `Optional[Bool]`
open.
:::

:::readable MojoGrimoire.Parse.Matched.reaches MojoGrimoire.Parse.Matched.reachesAll MojoGrimoire.Parse.neverMatches MojoGrimoire.Parse.Matched.literals? MojoGrimoire.Parse.repeatsLiterals
*Rule: cases that never run.* A case never runs when those before it cover all
the combinations that it may match. A case whose literals all stood before it
is still tested, but its block does not run. Such cases are checked like any
other.
:::

```pins
MojoGrimoire.Parse.CaseValue 14083233790169691008

MojoGrimoire.Parse.coverageLimit 4054109003436485271

MojoGrimoire.Parse.caseValues? 13123870924463306590

MojoGrimoire.Parse.Matched.covers 5857601307866345533

MojoGrimoire.Parse.Matched.coversAll 10606017524154394144

MojoGrimoire.Parse.covered 4985496825736436045

MojoGrimoire.Parse.Matched.reaches 3927235015986898681

MojoGrimoire.Parse.Matched.reachesAll 7096453699460371278

MojoGrimoire.Parse.neverMatches 14305899691884091501

MojoGrimoire.Parse.Matched.literals? 1531480263979826388

MojoGrimoire.Parse.repeatsLiterals 12358610691343260132
```
