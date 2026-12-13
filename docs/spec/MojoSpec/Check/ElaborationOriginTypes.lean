import VersoManual
import MojoGrimoire.Check.ElaborationOriginTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameter types of reference-returning calls" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.ParamsValid MojoGrimoire.Check.TempPrefixPreservation.asCallee_valid MojoGrimoire.Check.TempPrefixPreservation.findCallee_valid
Looking up a free function or a method called by its qualified name preserves its parameter types. A reflected method exchanges its first two arguments without changing the types permitted for either parameter.
:::

:::readable MojoGrimoire.Check.TempPrefixPreservation.call_valid MojoGrimoire.Check.TempPrefixPreservation.sliceMethod_origin MojoGrimoire.Check.TempPrefixPreservation.listMethod_origin MojoGrimoire.Check.TempPrefixPreservation.arrayMethod_valid MojoGrimoire.Check.TempPrefixPreservation.method_valid MojoGrimoire.Check.TempPrefixPreservation.refCallee_valid
In an accepted program, for any call that returns a reference, each explicit parameter of its resolved declaration has a valid type. An ordinary method handles its receiver separately. Implicit construction, copying and the supported list methods introduce no origin for a returned reference. Of the supported array methods, only `unsafe_get` returns a reference, into the array, and its one explicit parameter, the index, is an `Int`.
:::

```pins
MojoGrimoire.Check.TempPrefixPreservation.ParamsValid 1142464256374333103

MojoGrimoire.Check.TempPrefixPreservation.asCallee_valid 1273814562501443580

MojoGrimoire.Check.TempPrefixPreservation.findCallee_valid 18087117090538963088

MojoGrimoire.Check.TempPrefixPreservation.call_valid 16124029564536476582

MojoGrimoire.Check.TempPrefixPreservation.listMethod_origin 5151640709770009215

MojoGrimoire.Check.TempPrefixPreservation.method_valid 16910209200052324760

MojoGrimoire.Check.TempPrefixPreservation.refCallee_valid 9253002157158064937

MojoGrimoire.Check.TempPrefixPreservation.arrayMethod_valid 9735270301367902134

MojoGrimoire.Check.TempPrefixPreservation.sliceMethod_origin 11562679621038593077
```
