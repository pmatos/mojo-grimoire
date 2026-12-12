import VersoManual
import MojoGrimoire.Soundness.InitializerGrammarProof
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "From initializer syntax to the body rules" =>

:::moduleDocs
:::

The restrictions on initializer syntax supply the premises of the body rules in a program of the shared fragment.

:::readable MojoGrimoire.Soundness.initializerScalars_parts MojoGrimoire.Soundness.initializerActuals_fields MojoGrimoire.Soundness.initializerExpr_parts MojoGrimoire.Soundness.initializerArgs_parts
The scalar parameter restriction gives every ordinary parameter a scalar type and a name distinct from temporary names. Each nested call has a declared callee. Pairing arguments with parameters excludes every direct field argument at a mutable position, including in a recursive construction.
:::

:::readable MojoGrimoire.Soundness.initializerAtom_parts MojoGrimoire.Soundness.initializerField_parts MojoGrimoire.Soundness.initializerSource_parts
Every atom has the required type. Each field path denotes the same sequence of fields in validation and execution. Thus each source meets the corresponding rule for an atom, a field read, a scalar expression or a fieldwise construction.
:::

:::readable MojoGrimoire.Soundness.initializerBlock_writes MojoGrimoire.Soundness.initializerEligible_writes
The rules compose through each block, including unreachable suffixes. Each write uses the guarantee of an empty receiver only where the preceding statements permit it. Applying these rules from the initial receiver state covers the whole body of an eligible initializer.
:::

```pins

MojoGrimoire.Soundness.initializerScalars_parts 1192125340631481539

MojoGrimoire.Soundness.initializerActuals_fields 16753595636867014312

MojoGrimoire.Soundness.initializerExpr_parts 5624613495354391546

MojoGrimoire.Soundness.initializerArgs_parts 10115726836436402966

MojoGrimoire.Soundness.initializerAtom_parts 17762725844449787461

MojoGrimoire.Soundness.initializerField_parts 1600246756800998796

MojoGrimoire.Soundness.initializerSource_parts 1394601381744323734

MojoGrimoire.Soundness.initializerBlock_writes 4311327240369103830

MojoGrimoire.Soundness.initializerEligible_writes 12812578786698612304
```
