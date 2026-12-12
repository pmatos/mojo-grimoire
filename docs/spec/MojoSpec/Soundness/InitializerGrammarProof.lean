import VersoManual
import MojoGrimoire.Soundness.InitializerGrammarProof
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "From initializer syntax to the body rules" =>

:::moduleDocs
:::

The restrictions on initializer syntax supply the premises of the body rules in a program of the shared fragment.

:::readable MojoGrimoire.Soundness.initializerParams_parts MojoGrimoire.Soundness.initializerActuals_fields MojoGrimoire.Soundness.initializerExpr_parts MojoGrimoire.Soundness.initializerArgs_parts
Each parameter after the receiver has an ordinary name and is a scalar or a borrowed struct. Every nested call has a declared callee. Each argument that does not forward a borrow meets the scalar expression rules. Forwarded borrows require a read-only struct parameter at the same position. Pairing arguments with parameters excludes every direct field argument at a mutable position, including in a recursive construction.
:::

:::readable MojoGrimoire.Soundness.initializerAtom_parts MojoGrimoire.Soundness.initializerField_parts MojoGrimoire.Soundness.initializerSource_parts
Every atom has the required type. Each field path denotes the same sequence of fields in validation and execution. Thus each source meets the corresponding rule for an atom, a field read, a scalar expression or a fieldwise construction.
:::

:::readable MojoGrimoire.Soundness.initializerBlock_writes MojoGrimoire.Soundness.initializerEligible_writes
The rules compose through each block, including unreachable suffixes. Each write uses the guarantee of an empty receiver only where the preceding statements permit it. Applying these rules from the initial receiver state covers the whole body of an eligible initializer.
:::

```pins
MojoGrimoire.Soundness.initializerParams_parts 1085163125531272689

MojoGrimoire.Soundness.initializerActuals_fields 16753595636867014312

MojoGrimoire.Soundness.initializerExpr_parts 701551312081344704

MojoGrimoire.Soundness.initializerArgs_parts 13177847375802537676

MojoGrimoire.Soundness.initializerAtom_parts 17762725844449787461

MojoGrimoire.Soundness.initializerField_parts 1600246756800998796

MojoGrimoire.Soundness.initializerSource_parts 1394601381744323734

MojoGrimoire.Soundness.initializerBlock_writes 4311327240369103830

MojoGrimoire.Soundness.initializerEligible_writes 12812578786698612304
```
