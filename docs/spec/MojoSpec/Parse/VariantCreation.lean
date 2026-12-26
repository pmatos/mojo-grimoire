import VersoManual
import MojoGrimoire.Parse.VariantCreation
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.VariantCreation` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Making a variant: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.filledVariant?
*Rule: `V(init_with=f)`.* The function $`f` takes nothing and does not raise. Its result, of a type
that the variant lists, becomes the value of the variant without a move. A result of another type is an error of the
instantiation, `violatedConstraint`, and any other argument is a `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.variantCreation
*Rule: `V(x)` and `V(value=x)`.* A variant is made of one value, which moves in. Its type is that of $`x` by itself,
and must be one that the variant lists: a literal has its usual type, and nothing converts to a listed type.
Another variant of the same type is a value like any other, which $`V` does not list, and what a call without a result gives is
no `NoneType`. Both are a `violatedConstraint`. No other number of arguments, and no other name of one, fits an initializer.
:::

```pins
MojoGrimoire.Parse.filledVariant? 13574787643591406538

MojoGrimoire.Parse.variantCreation 13940542098010047492
```
