import VersoManual
import MojoGrimoire.Check.RefFacts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Bindings to a place and reads through references" =>

:::moduleDocs (fingerprint := "1704912302983745720")
:::

A valid binding `ref x = p` to a place declares a fresh name, whose origins are the places that `p` may be. Here a reference is a variable bound with `ref`: a `ref` or `mut` parameter is not one, and an origin may be such a parameter. An origin always starts from a variable that is no reference, because a reference reached through another one takes over the other's origins. Where ownership is validated, a read through a reference needs the reference still valid and each of its origins initialized.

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

:::readable MojoGrimoire.Check.RefFacts.refTarget_place (fingerprint := "16794707764552099553")
A valid reference to a place points into the places that the place may be, as they stand once its indices are validated. The place is read there, which changes nothing.
:::

:::readable MojoGrimoire.Check.RefFacts.refOfPlace_ok MojoGrimoire.Check.RefFacts.readPlace_refOfPlace (fingerprint := "15434393698347399212")
Reading a place and taking the reference it gives reads the variables in scope and changes nothing: the place's type, the places it may be and whether it may change are what the place gives, and the state stays where it was. A `ref` binding of a place with no memory origin is rejected on the way.
:::

:::readable MojoGrimoire.Check.RefFacts.refPlace_ok (fingerprint := "18354074782198495259")
A valid binding of `ref` to a place declares a name that no variable in scope has. It validates the indices of the place, reads the place, and adds one variable, wholly initialized. That variable is a reference whose origins are the places that the place may be. It may point into a temporary exactly when the place is reached through a reference that may.
:::

:::readable MojoGrimoire.Check.RefFacts.readPlace_root (fingerprint := "1828018076953395920")
A valid read of a place starts from a variable in scope.
:::

:::readable MojoGrimoire.Check.RefFacts.origins_ready MojoGrimoire.Check.RefFacts.readAlias_ok (fingerprint := "5112451252627947892")
Where ownership is validated, a valid read through a reference finds the reference not invalidated, the variable of each of its origins in scope, and each origin initialized.
:::
