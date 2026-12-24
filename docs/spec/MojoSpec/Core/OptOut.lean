import VersoManual
import MojoGrimoire.Core.OptOut
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.OptOut`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Traits that a struct opts out of: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.optedOut MojoGrimoire.Core.entryTrait MojoGrimoire.Core.malformedEntry MojoGrimoire.Core.entryMessage MojoGrimoire.Core.StructDecl.optsOut
*Definition: entries that opt out.* An entry of a struct's list of traits names
a trait, or opts out of one, `not K` or `not K else "message"`. An entry is
malformed with `not` written twice, with a message that is no string literal,
with a condition after `not K`, or with a message for a trait that the struct
does not opt out of.
:::

:::readable MojoGrimoire.Core.preludeParents
*Table: what the prelude's traits inherit.* `Copyable` and `RegisterPassable`
inherit `Movable`. `ImplicitlyCopyable` inherits `Copyable`.
`TrivialRegisterPassable` inherits `RegisterPassable`, `ImplicitlyCopyable` and
`Deinitable`. `Comparable` inherits `Equatable`. `KeyElement` inherits
`Movable`, `Hashable` and `Equatable`. `Iterator` inherits `Movable` and
`Deinitable`. Only `TrivialRegisterPassable` and `Iterator` give `Deinitable`: a
value that can be copied need not be one that can be destroyed.
:::

```pins
MojoGrimoire.Core.optedOut 9487883893210263963

MojoGrimoire.Core.entryTrait 2777962557660324675

MojoGrimoire.Core.malformedEntry 13641690535442013522

MojoGrimoire.Core.entryMessage 16072392987997598276

MojoGrimoire.Core.StructDecl.optsOut 4273166539444222859

MojoGrimoire.Core.preludeParents 11772806711604389869
```
