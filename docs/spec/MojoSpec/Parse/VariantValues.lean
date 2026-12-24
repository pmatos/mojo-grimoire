import VersoManual
import MojoGrimoire.Parse.VariantValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading and asking variants" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.typeOperand? MojoGrimoire.Parse.variantPlace?
*Rule: the value of a variant.* `v[T]`, for a type $`T` that $`v` lists, is the
place of its value. It can be read, assigned, changed in place, passed as
`mut` and referred to like an element of a list, and it is not copied for
that. It stops the program when $`v` holds a value of another type. Assigning
to it never changes the type that $`v` holds. For a type that $`v` does not list, it is
an error of the instantiation, `violatedConstraint`, after every error of a type.
A number or a text in the brackets is a `typeMismatch`.
:::

:::readable MojoGrimoire.Parse.variantArguments MojoGrimoire.Parse.variantCall? MojoGrimoire.Parse.typedMethodName
*Rule: calling a method for a type.* `isa`, `unwrap` and `unsafe_get` take one
type in brackets, and `replace` the type of the new value and then that of the old
one. Too few or too many are an `arityMismatch`. `set` takes the type that its argument
has by itself: a literal its usual type, and nothing converts to a type that $`v`
lists. A type that $`v` does not list is the error that `v[T]` gives.
:::

```pins

MojoGrimoire.Parse.typeOperand? 6275615992100085639

MojoGrimoire.Parse.variantPlace? 3770543289730095143

MojoGrimoire.Parse.variantArguments 16389939716123414253

MojoGrimoire.Parse.variantCall? 11514468178160768632

MojoGrimoire.Parse.typedMethodName 13031099314119928237
```
