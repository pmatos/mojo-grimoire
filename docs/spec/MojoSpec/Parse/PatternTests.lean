import VersoManual
import MojoGrimoire.Parse.PatternTests
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a pattern tests" =>

:::moduleDocs
:::

Once the type of the subject is known, a pattern is a list of tests, read from
left to right, and a list of names with the parts that they stand for.

:::readable MojoGrimoire.Parse.TestKey MojoGrimoire.Parse.PatternTest MojoGrimoire.Parse.PatternMeaning MojoGrimoire.Parse.PatternM
*Definition: tests.* A test asks which case a part of the subject has, or
whether the part satisfies a condition such as `part == e`. Alternatives
`p | q` are one test, which holds when the tests of `p` do or else those of
`q`. The tests for a case and for a literal have a *key*, by which
neighbouring cases of a `match` share them.
:::

:::readable MojoGrimoire.Parse.PartChoice MojoGrimoire.Parse.bothNames MojoGrimoire.Parse.sameNames
*Rule: names of alternatives.* Both sides of `p | q` bind the same names, each
in the same way and to parts of the same type, else the pattern is an
`invalidPattern`. When it binds names, which side matched is remembered, and
decides which parts they stand for. A name for the rest of a list needs `var`
there.
:::

:::readable MojoGrimoire.Parse.isLiteral MojoGrimoire.Parse.literalMeaning MojoGrimoire.Parse.PatternTest.literally MojoGrimoire.Parse.PatternTest.allLiterally
*Rule: literals.* A literal pattern `l`, and `== l`, match a value `v` when
`v == l`, with the `==` that the type of `v` has. When the subject is itself a
literal, the two are compared as literals are.
:::

:::readable MojoGrimoire.Parse.testing MojoGrimoire.Parse.testingCase MojoGrimoire.Parse.unshared MojoGrimoire.Parse.caseTest
*Rule: cases.* `.c`, `E.c` and `U.c(p, q)` match a value of the case `c` whose
held values match the patterns. The parentheses are there exactly when the
type is a `union`. An `Optional` has the cases `some`, which holds its value,
and `none`. There `.some` alone matches too, and says nothing about the value.
A type without cases gives no type for the case `.c(p)`: `caseWithoutType`. There
`.c` alone is an `unknownAttribute`, and so is either on a `Bool`. For a `DType`,
`.c` tests whether the value equals that member.
:::

:::readable MojoGrimoire.Parse.structMismatch MojoGrimoire.Parse.patternTy
*Rule: structs.* `S(x=p, y=q)` matches a value of the struct `S` whose fields
`x` and `y` match, tested in the order written. A field that is left out can
have any value. Naming a field that `S` does not have is an
`unknownAttribute`. The pattern of another type than that of the subject, a
field named twice, and a part without the name of its field are an
`invalidPattern`.
:::

:::readable MojoGrimoire.Parse.patternMeaning MojoGrimoire.Parse.patternMeanings MojoGrimoire.Parse.fieldMeanings MojoGrimoire.Parse.elementMeanings
*Rule: the meaning of a pattern.* The tests of a pattern are those of its
parts, in order, after the one that the pattern itself makes:

- `_` and a name test nothing;
- `== e` and a member such as `c.x` test whether the part equals that value;
- `(p, q)` matches a tuple of as many elements, whose parts are tested in
  order;
- `[p, q]` tests the length and then the elements, and matches also a tuple of
  as many elements;
- `p as a` tests `p`, and `a` names the whole part that it is matched with.
:::

:::readable MojoGrimoire.Parse.Matched MojoGrimoire.Parse.Matched.refutable MojoGrimoire.Parse.Matched.anyRefutable
*Definition: which values match.* To know whether a `match` is complete, a
pattern counts by the values that it matches: all, those of one case, those
whose parts match, or those of either side. A test for equality other than
with `True` and `False` counts for none. A pattern that can fail is
*refutable*.
:::

:::readable MojoGrimoire.Parse.CaseValue MojoGrimoire.Parse.coverageLimit MojoGrimoire.Parse.caseValues? MojoGrimoire.Parse.Matched.covers MojoGrimoire.Parse.Matched.coversAll MojoGrimoire.Parse.covered
*Rule: coverage.* The cases before cover a type when one of them matches every
value, or when the type has finitely many combinations of cases and each is
matched by one of them. `Bool`, an `enum`, a `union` and `Optional` have their
cases as combinations, and a tuple or a struct of such types the combinations
of its parts, up to 1024. A case that looks further into what a case holds
covers nothing: `.some(True)` and `.some(False)` together leave `Optional[Bool]`
open.
:::

:::readable MojoGrimoire.Parse.Matched.reaches MojoGrimoire.Parse.Matched.reachesAll MojoGrimoire.Parse.neverMatches MojoGrimoire.Parse.Matched.literals? MojoGrimoire.Parse.repeatsLiterals
*Rule: cases that never run.* A case never runs when those before it cover all
the combinations that it may match. A case whose literals all stood before it
is still tested, but its block does not run. Such cases are checked like any
other.
:::

```pins

MojoGrimoire.Parse.TestKey 2375457687866925151

MojoGrimoire.Parse.PatternTest 215399739551876743

MojoGrimoire.Parse.PatternMeaning 17280596754082003828

MojoGrimoire.Parse.PatternM 9872458201107339121

MojoGrimoire.Parse.PartChoice 3364515434906637276

MojoGrimoire.Parse.bothNames 9279376186014872310

MojoGrimoire.Parse.sameNames 11722940628588362499

MojoGrimoire.Parse.isLiteral 5641594443303498916

MojoGrimoire.Parse.literalMeaning 15626893362957441477

MojoGrimoire.Parse.PatternTest.literally 16473273115939977324

MojoGrimoire.Parse.PatternTest.allLiterally 15295393255416830229

MojoGrimoire.Parse.testing 12268713697383525951

MojoGrimoire.Parse.testingCase 15197263532349148946

MojoGrimoire.Parse.unshared 15314197894951008164

MojoGrimoire.Parse.caseTest 15296066541544672917

MojoGrimoire.Parse.structMismatch 17299385898321070936

MojoGrimoire.Parse.patternTy 15026423680891696961

MojoGrimoire.Parse.fieldMeanings 546030779660563135

MojoGrimoire.Parse.patternMeaning 6894987273904471698

MojoGrimoire.Parse.patternMeanings 7780839418056936117

MojoGrimoire.Parse.elementMeanings 3588718710831264670

MojoGrimoire.Parse.Matched 4664313712460048040

MojoGrimoire.Parse.Matched.refutable 17213757675582402820

MojoGrimoire.Parse.Matched.anyRefutable 10794148824274374275

MojoGrimoire.Parse.CaseValue 14083233790169691008

MojoGrimoire.Parse.coverageLimit 4054109003436485271

MojoGrimoire.Parse.caseValues? 2493817610676436828

MojoGrimoire.Parse.Matched.covers 5857601307866345533

MojoGrimoire.Parse.Matched.coversAll 10606017524154394144

MojoGrimoire.Parse.covered 4985496825736436045

MojoGrimoire.Parse.Matched.reaches 3927235015986898681

MojoGrimoire.Parse.Matched.reachesAll 7096453699460371278

MojoGrimoire.Parse.neverMatches 14305899691884091501

MojoGrimoire.Parse.Matched.literals? 4860365698806923865

MojoGrimoire.Parse.repeatsLiterals 12358610691343260132
```
