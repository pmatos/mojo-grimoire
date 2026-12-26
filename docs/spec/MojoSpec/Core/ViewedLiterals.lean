import VersoManual
import MojoGrimoire.Core.ViewedLiterals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Core.ViewedLiterals` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Literals that a call views: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.viewsList MojoGrimoire.Core.Param.viewsLiteral
*Definition: a literal that a parameter views.* A call gives a list literal to a
parameter that takes a view of its elements as the list that it is, and the
parameter shows all of it. A view that changes its elements (`MutSpan`) takes no literal. The literal may fill a hidden variable, when what the
call returns points into the list.
:::

```pins

MojoGrimoire.Core.viewsList 1030642864308811073

MojoGrimoire.Core.Param.viewsLiteral 1624378149403810479
```
