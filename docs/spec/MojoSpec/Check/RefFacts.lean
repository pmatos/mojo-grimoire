import VersoManual
import MojoGrimoire.Check.RefFacts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Bindings to a place and reads through references" =>

:::moduleDocs (fingerprint := "10279107442601914654")
:::

A valid binding `ref x = p` to a place declares a fresh name, whose origins are the places that `p` may be. Here a reference is a variable bound with `ref`: a `ref` or `mut` parameter is not one, and an origin may be such a parameter. An origin always starts from a variable that is no reference, because a reference reached through another one takes over the other's origins. Where ownership is validated, a read through a reference needs the reference still valid and each of its origins initialized. A binding or a return locates the place without reading it, so it needs only a reference on the way to be valid, not the place to be initialized.

:::readable MojoGrimoire.Check.RefFacts.splitPlace_field MojoGrimoire.Check.RefFacts.splitPlace_index MojoGrimoire.Check.RefFacts.splitPlace_transferred MojoGrimoire.Check.RefFacts.rebase_var MojoGrimoire.Check.RefFacts.rebase_field MojoGrimoire.Check.RefFacts.rebase_index MojoGrimoire.Check.RefFacts.rebase_transferred MojoGrimoire.Check.RefFacts.resolvePlace_alias MojoGrimoire.Check.RefFacts.resolvePlace_plain (fingerprint := "14846912909730983598")
A field of a place, an element of it and the place reached through `q^` start from the same variable as the place. Rebasing a place onto an origin replaces its variable by the origin and keeps each field, index and `q^` above it. A place reached through a reference may be the same place in each of the reference's origins, and a place whose variable is no reference may only be itself.
:::

:::readable MojoGrimoire.Check.RefFacts.Rooted (fingerprint := "3554145576542223703")
*Definition: rooted references.* The references among the variables in scope are rooted when each origin of each reference starts from a variable in scope that is no reference.
:::

:::readable MojoGrimoire.Check.RefFacts.Rooted.resolve MojoGrimoire.Check.RefFacts.Rooted.push (fingerprint := "7590983703451107287")
When the references are rooted, the places that a place may be start from variables in scope that are no references, if the place itself starts from a variable in scope. A new variable of a fresh name keeps the references rooted, provided that its own origins, when it is a reference, start from such variables.
:::

:::readable MojoGrimoire.Check.RefFacts.typedFirst_throw (fingerprint := "10169527132606996072")
An operation that is always rejected stays rejected when its operands are typed first.
:::

:::readable MojoGrimoire.Check.RefFacts.refTarget_place (fingerprint := "3866813114772699223")
A valid reference to a place points into the places that the place may be, as they stand once its indices are validated. The place is located there, which changes nothing and reads no value.
:::

:::readable MojoGrimoire.Check.RefFacts.refPlace_ok (fingerprint := "15938036235388958805")
A valid binding of `ref` to a place declares a name that no variable in scope has. It validates the indices of the place, locates the place, and adds one variable, wholly initialized. That variable is a reference whose origins are the places that the place may be. It may point into a temporary exactly when the place is reached through a reference that may. The place itself need not be initialized: a binding is no use of it.
:::

:::readable MojoGrimoire.Check.RefFacts.readPlace_root MojoGrimoire.Check.RefFacts.locatePlace_root (fingerprint := "2169661891408557065")
A valid read or reference target starts from a variable in scope.
:::

:::readable MojoGrimoire.Check.RefFacts.origins_ready MojoGrimoire.Check.RefFacts.readAlias_ok (fingerprint := "5112451252627947892")
Where ownership is validated, a valid read through a reference finds the reference not invalidated, the variable of each of its origins in scope, and each origin initialized.
:::
