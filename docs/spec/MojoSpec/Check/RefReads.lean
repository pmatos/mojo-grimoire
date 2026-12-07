import VersoManual
import MojoGrimoire.Check.RefReads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reads through a reference to an `Int` or a `Bool`" =>

:::moduleDocs (fingerprint := "15995509000952607079")
:::

A valid read of a variable bound with `ref` to an `Int` or a `Bool`, by reference or as a copy, gives the variable's type and changes nothing. An `Int` and a `Bool` are implicitly copyable. Where ownership is validated, the reference is still valid and each of its origins is initialized.

:::readable MojoGrimoire.Check.RefFacts.readVar_ty (fingerprint := "12464029897306652352")
A valid read of a variable in scope gives the variable's declared type and leaves the validation state unchanged.
:::

:::readable MojoGrimoire.Check.RefFacts.implicit_scalar (fingerprint := "6811288808769382488")
A copy of an `Int` or a `Bool` is never rejected and leaves the validation state unchanged.
:::

:::readable MojoGrimoire.Check.RefFacts.checkedAliasVar (fingerprint := "1687173976419209571")
A valid read of a variable bound with `ref`, of type `Int` or `Bool`, by reference or as a copy, gives the variable's type and leaves the validation state unchanged. In reachable code, in the phase that validates ownership, the reference is not invalidated, and the variable of each of its origins is in scope with the origin initialized.
:::
