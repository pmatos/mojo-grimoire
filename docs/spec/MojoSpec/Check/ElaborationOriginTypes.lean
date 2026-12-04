import VersoManual
import MojoGrimoire.Check.ElaborationOriginTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameter types of reference-returning calls" =>

:::moduleDocs (fingerprint := "3314410182290623023")
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.ParamsValid MojoGrimoire.Check.TempPrefixPreservation.asCallee_valid MojoGrimoire.Check.TempPrefixPreservation.findCallee_valid (fingerprint := "8041997435616979807")
Looking up a free function or a method called by its qualified name preserves its parameter types. A reflected method exchanges its first two arguments without changing the types permitted for either parameter.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.call_valid MojoGrimoire.Check.TempPrefixPreservation.listMethod_origin MojoGrimoire.Check.TempPrefixPreservation.method_valid MojoGrimoire.Check.TempPrefixPreservation.refCallee_valid (fingerprint := "15537064019218408247")
In an accepted program, for any call that returns a reference, each explicit parameter of its resolved declaration has a valid type. An ordinary method handles its receiver separately. Implicit construction, copying and the supported list methods introduce no origin for a returned reference.
:::
