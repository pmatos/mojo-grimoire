import VersoManual
import MojoGrimoire.Check.MayRaise
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.MayRaise`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Expressions that may raise: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.operatorSig MojoGrimoire.Check.methodRaisesAt MojoGrimoire.Check.raisesIn MojoGrimoire.Check.anyRaisesIn MojoGrimoire.Check.placeRaisesIn MojoGrimoire.Check.stmtRaisesIn
*Definition: a statement that may raise.* It may raise when it calls a function,
a method, an operator's method or a function value that is declared with
`raises`, anywhere in its expressions and in the places it names. The type of the
receiver says which method is called. Of the methods of a list and of an array,
only `index` raises.
:::

```pins
MojoGrimoire.Check.operatorSig 15148953515391628599

MojoGrimoire.Check.methodRaisesAt 15817478055371375907

MojoGrimoire.Check.raisesIn 10091524491597174953

MojoGrimoire.Check.anyRaisesIn 15470382343882558146

MojoGrimoire.Check.placeRaisesIn 7038001095893028563

MojoGrimoire.Check.stmtRaisesIn 13305304113530773240
```
