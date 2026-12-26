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

:::readable MojoGrimoire.Comptime.patternNames MojoGrimoire.Comptime.patternNamesIn MojoGrimoire.Comptime.alternativesOf MojoGrimoire.Comptime.alternativesIn MojoGrimoire.Comptime.namesPart MojoGrimoire.Comptime.namesParts
*Definition: the names of a pattern.* A name stands after `as` or alone. A
pattern with names on both sides of a `|` is as many patterns, tried in order.
:::

:::readable MojoGrimoire.Comptime.asksCall MojoGrimoire.Comptime.namedCall MojoGrimoire.Comptime.askedInside
*Rule: patterns that look inside a constant.* `.c(p, q)` for what a case holds,
`.some` and `.none`, `S(x=p)` for a struct and `[p, *a]` for a sequence match a
constant when they match the same value in a `match`. A plain name is a constant
for its part. `var` or `ref` before it, and a name after `as` for a part, are
an `invalidPattern`.
:::

:::readable MojoGrimoire.Comptime.looksInside MojoGrimoire.Comptime.constantPart MojoGrimoire.Comptime.askedOf MojoGrimoire.Comptime.askedOfParts
*Rule: patterns of constants.* A literal, `== e`, a member such as `S.A` and a
case such as `.a` ask whether the constant equals it. The subject may be a type,
as in `case ==Int`. A tuple pattern asks its parts one by one, unless one of
them looks inside its part. Only the whole subject may have a name after `as`.
:::

:::readable MojoGrimoire.Comptime.subjectName MojoGrimoire.Comptime.fitsCall MojoGrimoire.Comptime.fitCheck MojoGrimoire.Comptime.matchesAll MojoGrimoire.Comptime.asksNothing MojoGrimoire.Comptime.allAskNothing MojoGrimoire.Comptime.subjectOf
*Rule: the subject.* The subject is a constant. A pattern that looks inside it
is an error unless its type is one that the pattern can match, whether or not
the case is chosen. `Bool.MAX` asks for a case of `Bool`, which has only `True` and `False`.
:::

:::readable MojoGrimoire.Comptime.constantsOf MojoGrimoire.Comptime.constantDecls MojoGrimoire.Comptime.withConstants MojoGrimoire.Comptime.patternBlocks
*Rule: the names.* The names of a pattern are constants of the block that it
guards, and the condition after `if` in a `case` sees them too.
:::

:::readable MojoGrimoire.Comptime.ctIf MojoGrimoire.Comptime.firstHolding
*Rule: alternatives.* `case (1, k) | (k, 1):` runs its block with the $`k` of
the first alternative that matches and whose condition holds.
:::

:::readable MojoGrimoire.Comptime.coversCall MojoGrimoire.Comptime.noWay MojoGrimoire.Comptime.caseChain
*Rule: `comptime match`.* The cases are a `comptime if` with an `elif` for each
case after the first. When no case matches, nothing runs. Each block is checked,
whether or not it is chosen. When the cases without an `if` cover every value of
the subject's type, as they would in a `match`, no path goes past the last, so
a function whose cases all return needs no `return` after them.
:::

:::readable MojoGrimoire.Comptime.anyAsked MojoGrimoire.Comptime.firstAsked MojoGrimoire.Comptime.ctGuard MojoGrimoire.Comptime.asOne MojoGrimoire.Comptime.withSubject MojoGrimoire.Comptime.withoutPattern MojoGrimoire.Comptime.withoutPatterns
*Rule: the other statements.* `comptime if case p = e` chooses its block when
$`p` matches $`e`. `comptime guard c else:` runs its block when $`c` is false,
and the block must leave the function or the loop. The names of a
`comptime guard case` are constants from there to the end of the block around
it. When its pattern has alternatives, they are those of the first that matches.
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

MojoGrimoire.Comptime.askedOf 2168801455678251224

MojoGrimoire.Comptime.askedOfParts 16036298768702797010

MojoGrimoire.Comptime.subjectName 15724417657150038628

MojoGrimoire.Comptime.subjectOf 2586259550459208281

MojoGrimoire.Comptime.constantsOf 7271115820825355916

MojoGrimoire.Comptime.constantDecls 856097826540168018

MojoGrimoire.Comptime.withConstants 1260513589037357971

MojoGrimoire.Comptime.patternBlocks 10372332140704250354

MojoGrimoire.Comptime.ctIf 2006120363436345318

MojoGrimoire.Comptime.firstHolding 321868463269694467

MojoGrimoire.Comptime.caseChain 2720267537811656365

MojoGrimoire.Comptime.ctGuard 4130584800556486775

MojoGrimoire.Comptime.asOne 5952929102974069147

MojoGrimoire.Comptime.withSubject 8731830189700571918

MojoGrimoire.Comptime.withoutPattern 3118531367127244259

MojoGrimoire.Comptime.withoutPatterns 375983403706270950

MojoGrimoire.Comptime.patternNames 2245971472635735546

MojoGrimoire.Comptime.patternNamesIn 6623533445998448044

MojoGrimoire.Comptime.alternativesOf 16979204354832607244

MojoGrimoire.Comptime.alternativesIn 13367847547255077293

MojoGrimoire.Comptime.namesPart 3583890608971042089

MojoGrimoire.Comptime.namesParts 6000086868778072132

MojoGrimoire.Comptime.asksCall 2515015605346547892

MojoGrimoire.Comptime.namedCall 6063671009204689251

MojoGrimoire.Comptime.askedInside 11390908381783953862

MojoGrimoire.Comptime.looksInside 6760197417078180840

MojoGrimoire.Comptime.fitsCall 8880871310499203622

MojoGrimoire.Comptime.fitCheck 14900813227582723759

MojoGrimoire.Comptime.matchesAll 1016942671925888558

MojoGrimoire.Comptime.asksNothing 7881304512557812390

MojoGrimoire.Comptime.allAskNothing 944782925457259156

MojoGrimoire.Comptime.coversCall 13109348922174667945

MojoGrimoire.Comptime.noWay 6932512448737563585

MojoGrimoire.Comptime.anyAsked 13157869056834164628

MojoGrimoire.Comptime.firstAsked 13330797254165157636
```
