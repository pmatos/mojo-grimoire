import VersoManual
import MojoGrimoire.Soundness.ListDeclCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a list declaration" =>

:::moduleDocs
:::

The literal of a list declaration is validated as the initializer of `List[u]`: each element as an owned argument of the type `u`, then each place it reads, again, once every element is evaluated. A valid declaration types every element at `u`, and adds the list, initialized, to the variables.

:::readable MojoGrimoire.Soundness.literalPlaceLocs_of_opExpr MojoGrimoire.Soundness.literalElemLocs_scalar MojoGrimoire.Soundness.checkedListLiteral
In a program of the fragment of struct parameters and a scope of its variables with ordinary names, a valid list literal of the type `List[u]`, with `u` an `Int` or a `Bool`, whose elements are expressions of the fragment that use list variables and references only where the fragment allows, changes nothing but the changes recorded, has its type, and types each element at `u`, whether it is read by value or by reference.
:::

:::readable MojoGrimoire.Soundness.list_visible MojoGrimoire.Soundness.list_declarable MojoGrimoire.Soundness.checkedListInitValue
A `List[u]`, with `u` an `Int` or a `Bool`, names no hidden type and may be declared. In the same scope, a valid list literal as the initializer of a `List[u]`, by value or by reference, reads the state and types each element at `u`.
:::

:::readable MojoGrimoire.Soundness.checkedListDecl
In the same scope, a valid list declaration of a name other than `_` has a fresh name and types each element of its literal at `u`. The declaration prepends one local, initialized, to the current scope; the changes its literal records are all else it changes.
:::

```pins
MojoGrimoire.Soundness.literalPlaceLocs_of_opExpr 9712983861576893711

MojoGrimoire.Soundness.literalElemLocs_scalar 9631910351951185771

MojoGrimoire.Soundness.checkedListLiteral 7791207911390909194

MojoGrimoire.Soundness.list_visible 16856061442217733845

MojoGrimoire.Soundness.list_declarable 12931197709493773185

MojoGrimoire.Soundness.checkedListInitValue 4912072154388896508

MojoGrimoire.Soundness.checkedListDecl 12754258320231549680
```
