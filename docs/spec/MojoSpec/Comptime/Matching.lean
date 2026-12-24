import VersoManual
import MojoGrimoire.Comptime.Matching
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Patterns of compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.PatternStop MojoGrimoire.Comptime.outsideCall MojoGrimoire.Comptime.PatternStop.stmt MojoGrimoire.Comptime.Asked MojoGrimoire.Comptime.Asked.and MojoGrimoire.Comptime.allOf? MojoGrimoire.Comptime.bothAsked MojoGrimoire.Comptime.mergedAsked
*Definition: what a pattern asks.* A pattern stands for alternatives, each a
list of conditions that all hold, with the constant for each of its names.
Alternatives without names are one condition, with `or` between them.
:::

:::readable MojoGrimoire.Comptime.constantPart MojoGrimoire.Comptime.askedOf MojoGrimoire.Comptime.askedOfParts
*Rule: patterns of constants.* A literal, `== e`, a member such as `S.A` and a
case such as `.a` ask whether the constant equals it. The subject may be a type,
as in `case ==Int`. A tuple pattern asks its parts one by one. A plain name is a
constant for its part, and `var` or `ref` before it is an error. Patterns for
what a case of a `union` holds, for structs and for lists are not specified.
:::

:::readable MojoGrimoire.Comptime.partsCall MojoGrimoire.Comptime.tupleChecks MojoGrimoire.Comptime.tupleChecksIn MojoGrimoire.Comptime.subjectName MojoGrimoire.Comptime.subjectOf
*Rule: the subject.* The subject is a constant. A tuple pattern is an error
unless the subject, or the part that it stands for, is a tuple of its
length.
:::

:::readable MojoGrimoire.Comptime.constantsOf MojoGrimoire.Comptime.constantDecls MojoGrimoire.Comptime.withConstants MojoGrimoire.Comptime.patternBlocks
*Rule: the names.* The names of a pattern are constants of the block that it
guards, and the condition after `if` in a `case` sees them too.
:::

:::readable MojoGrimoire.Comptime.ctIf MojoGrimoire.Comptime.firstHolding
*Rule: alternatives.* `case (1, k) | (k, 1):` runs its block with the $`k` of
the first alternative that matches and whose condition holds.
:::

:::readable MojoGrimoire.Comptime.coversOf MojoGrimoire.Comptime.coversOf.partsOf MojoGrimoire.Comptime.casesIn MojoGrimoire.Comptime.tuplesIn MojoGrimoire.Comptime.constantValues? MojoGrimoire.Comptime.constantsCovered
*Definition: cases that cover every value.* As for a `match` of the running
program, a pattern that matches everything covers, and so does one for each
case of a `Bool` or an `enum`, or for each combination of them in a tuple.
:::

:::readable MojoGrimoire.Comptime.caseChain
*Rule: `comptime match`.* The cases are a `comptime if` with an `elif` for each
case after the first. The case with which they cover every value is the `else`,
so a function whose cases all return needs no `return` after them. When no case
matches, nothing runs. Each block is checked, whether or not it is chosen.
:::

:::readable MojoGrimoire.Comptime.ctGuard MojoGrimoire.Comptime.asOne MojoGrimoire.Comptime.withSubject MojoGrimoire.Comptime.withoutPattern MojoGrimoire.Comptime.withoutPatterns
*Rule: the other statements.* `comptime if case p = e` chooses its block when
$`p` matches $`e`. `comptime guard c else:` runs its block when $`c` is false,
and the block must leave the function or the loop. The names of a
`comptime guard case` are constants from there to the end of the block around
it.
:::

```pins

MojoGrimoire.Comptime.PatternStop 12639557237681367573

MojoGrimoire.Comptime.outsideCall 15193307636279146454

MojoGrimoire.Comptime.PatternStop.stmt 17000059141957639131

MojoGrimoire.Comptime.Asked 18114870173685747871

MojoGrimoire.Comptime.Asked.and 4701975819859934779

MojoGrimoire.Comptime.allOf? 12455819491523052896

MojoGrimoire.Comptime.bothAsked 9594819280425979556

MojoGrimoire.Comptime.mergedAsked 11872741838615254246

MojoGrimoire.Comptime.constantPart 13156399650539036339

MojoGrimoire.Comptime.askedOf 8155509725996698852

MojoGrimoire.Comptime.askedOfParts 5262768390169015891

MojoGrimoire.Comptime.partsCall 8709127197176819698

MojoGrimoire.Comptime.tupleChecks 5049999240571035855

MojoGrimoire.Comptime.tupleChecksIn 4682663273803938434

MojoGrimoire.Comptime.subjectName 15724417657150038628

MojoGrimoire.Comptime.subjectOf 1414729136025788410

MojoGrimoire.Comptime.constantsOf 7271115820825355916

MojoGrimoire.Comptime.constantDecls 856097826540168018

MojoGrimoire.Comptime.withConstants 1260513589037357971

MojoGrimoire.Comptime.patternBlocks 10372332140704250354

MojoGrimoire.Comptime.ctIf 2006120363436345318

MojoGrimoire.Comptime.firstHolding 321868463269694467

MojoGrimoire.Comptime.coversOf 4228184665255180943

MojoGrimoire.Comptime.coversOf.partsOf 6819662605290477531

MojoGrimoire.Comptime.casesIn 16409383569384299461

MojoGrimoire.Comptime.tuplesIn 2218168002416372681

MojoGrimoire.Comptime.constantValues? 5880628057629838466

MojoGrimoire.Comptime.constantsCovered 16745733522117042560

MojoGrimoire.Comptime.caseChain 12827100065747165844

MojoGrimoire.Comptime.ctGuard 4130584800556486775

MojoGrimoire.Comptime.asOne 5952929102974069147

MojoGrimoire.Comptime.withSubject 8731830189700571918

MojoGrimoire.Comptime.withoutPattern 12808262151711198242

MojoGrimoire.Comptime.withoutPatterns 5535891396917522399
```
