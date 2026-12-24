import VersoManual
import MojoGrimoire.Parse.TraitList
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.TraitList` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails when
the Lean changes under it.
-/

#doc (Manual) "The traits of a struct: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.traitComposition MojoGrimoire.Parse.entryMessageText MojoGrimoire.Parse.traitEntry MojoGrimoire.Parse.conformances
*Definition: the list of traits.*

$$`\begin{array}{lcl}
\mathit{traits} & ::= & (\,) \mid (\mathit{entry}~(,~\mathit{entry})^*~,^?) \\
\mathit{entry} & ::= & \mathit{composition} \mid \mathsf{not}~\mathit{composition}~(\mathsf{else}~e)^? \\
\mathit{composition} & ::= & \mathit{trait}~(\mathbin{\&}~\mathit{trait})^* \\
\mathit{trait} & ::= & \mathit{name} \mid \mathit{ftype} \mid (\mathit{composition})
\end{array}`

An entry after `not` is a trait that the struct opts out of, with the message
of the errors about it. An unknown trait name fails resolution. Empty
parentheses after the name declare no conformances. Each entry in the comma list
may join names with `&`, and the list may end with a comma. For example,
`S((Movable & Copyable),)` declares the same traits in the same order as
`S(Movable, Copyable)`. An entry that no list may hold, such as one with `not`
twice, is kept, and is an error once the traits are checked.
:::

```pins
MojoGrimoire.Parse.traitComposition 8742463182203813731

MojoGrimoire.Parse.entryMessageText 5834612594361004107

MojoGrimoire.Parse.traitEntry 235746840999649216

MojoGrimoire.Parse.conformances 11315483092685860768
```
