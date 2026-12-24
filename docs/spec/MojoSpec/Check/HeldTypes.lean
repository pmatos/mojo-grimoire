import VersoManual
import MojoGrimoire.Check.HeldTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.HeldTypes` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "What a type holds: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.tupleTypes? MojoGrimoire.Check.heldTy?
*Definition: the types that a tuple and an optional value hold.* The types of the
elements of a tuple are those of the fields of its type's declaration. The type of
what an optional value holds is read from its declaration too.
:::

:::readable MojoGrimoire.Check.variantTypes?
*Definition: the types of a variant.* They are read from the declaration of its
type, which has a hidden list for each.
:::

```pins
MojoGrimoire.Check.tupleTypes? 3105195587257595286

MojoGrimoire.Check.heldTy? 17553294136030221065

MojoGrimoire.Check.variantTypes? 6001181936901989265
```
