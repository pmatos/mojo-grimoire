import VersoManual
import MojoGrimoire.Comptime.PatternValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a pattern asks of a constant: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.onlyName MojoGrimoire.Comptime.onlyNames MojoGrimoire.Comptime.namesElement MojoGrimoire.Comptime.anyNamesElement MojoGrimoire.Comptime.matchingOne MojoGrimoire.Comptime.matchingAll MojoGrimoire.Comptime.hiddenFunction MojoGrimoire.Comptime.matchedValue?
*Definition: a constant in a `match`.* A pattern for a constant is one for the
same value in a `match`, in a function of its own that runs when the constant is
needed. The function has at most one name of the pattern, and gives the value of
its part. A part that a case holds moves out of the value, and an element of a
sequence is copied, with `copy()` where its type has no implicit copy.
:::

:::readable MojoGrimoire.Comptime.patternAnswer?
*Rule: matches and names.* The pattern matches when that `match` runs its case,
and a name is the value that its part has there. In a declaration with parameters
neither is known, so both are values of which only the type is. After
`[p, *a]`, $`a` is a view of a constant, which only code of compile time can
use: a use in the running program is a `notMaterializable`.
:::

:::readable MojoGrimoire.Comptime.coversEvery
*Rule: coverage.* Patterns cover the type of a constant by the rule for a
`match` (`covered`), whatever its value is.
:::

:::readable MojoGrimoire.Comptime.checkFits
*Rule: patterns that no value fits.* The errors of the pattern in a `match` are
errors of the declaration that has it, also when no call reaches it.
:::

```pins

MojoGrimoire.Comptime.onlyName 2141434162613519339

MojoGrimoire.Comptime.onlyNames 17888629595918239251

MojoGrimoire.Comptime.namesElement 6025996918957912434

MojoGrimoire.Comptime.anyNamesElement 10980431817508666498

MojoGrimoire.Comptime.matchingOne 7692745513472050763

MojoGrimoire.Comptime.matchingAll 10331283560104419310

MojoGrimoire.Comptime.hiddenFunction 6479957804383404073

MojoGrimoire.Comptime.matchedValue? 6178811687735322239

MojoGrimoire.Comptime.patternAnswer? 5200372754522034287

MojoGrimoire.Comptime.coversEvery 182179897758860853

MojoGrimoire.Comptime.checkFits 14394086934249451651
```
