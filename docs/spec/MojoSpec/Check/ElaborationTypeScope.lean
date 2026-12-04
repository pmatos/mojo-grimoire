import VersoManual
import MojoGrimoire.Check.ElaborationTypeScope
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Visible storage types" =>

:::moduleDocs (fingerprint := "17076413424278992016")
:::

:::readable MojoGrimoire.Check.TypeCleanup.Extends MojoGrimoire.Check.TypeCleanup.Extends.refl MojoGrimoire.Check.TypeCleanup.Extends.trans MojoGrimoire.Check.TypeCleanup.lookup_source (fingerprint := "70050599558476739")
One scope extends another when every visible variable of the first is visible in the second with the same declared type and access. The second scope can hold extra hidden variables and a different initialization history. Extension is reflexive and transitive. Looking up a variable observes its visible binding and changes nothing.
:::

:::readable MojoGrimoire.Check.TypeCleanup.lift_same MojoGrimoire.Check.TypeCleanup.preserves_place MojoGrimoire.Check.TypeCleanup.replace_scope MojoGrimoire.Check.TypeCleanup.Legal MojoGrimoire.Check.TypeCleanup.Legal.extends (fingerprint := "14516632660524632480")
In an extended scope every place with a type keeps that type, whether it is a root, a field or an indexed place. Replacing a binding with one of the same name, type and access gives an extension in both directions, including in the presence of shadowed names. Storage that can be destroyed has a visible binding and a declared type, is writable, and is a root or a named field: an index or a local reference does not identify independent storage. Such storage stays destructible in an extended scope.
:::
