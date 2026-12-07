import VersoManual
import MojoGrimoire.Soundness.ListDeclCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating a list declaration" =>

:::moduleDocs (fingerprint := "17214971966177156324")
:::

The literal of a list declaration is validated as the initializer of `List[u]`: each element as an owned argument of the type `u`, then each place it reads, again, once every element is evaluated. A valid declaration types every element at `u`, and adds the list, initialized, to the variables.

:::readable MojoGrimoire.Soundness.checkedListLiteral (fingerprint := "2646863985330317549")
In a scope whose variables are scalars, or lists of scalars for the list variables, with ordinary names, a valid list literal of scalar elements that avoid the list variables and none of whose calls runs code of a struct, of the type `List[u]` with `u` an `Int` or a `Bool`, changes nothing but the changes recorded, has its type, and types each element at `u`.
:::

:::readable MojoGrimoire.Soundness.checkedListDecl (fingerprint := "7465478990622163882")
In the same scope, a valid list declaration has a fresh name and types each element of its literal at `u`. The declaration prepends one local, initialized, to the current scope; the changes its literal records are all else it changes.
:::
