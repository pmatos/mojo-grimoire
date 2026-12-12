import VersoManual
import MojoGrimoire.Soundness.InitializerSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expressions in initializer assignments and conditions" =>

:::moduleDocs
:::

A scalar field can be read in an expression while other fields are still blank. The same initialization requirement applies in an assignment and in a condition.

:::readable MojoGrimoire.Soundness.InitializerSource.noConv MojoGrimoire.Soundness.InitializerSource MojoGrimoire.Soundness.InitializerSource.mode MojoGrimoire.Soundness.InitializerSource.plain
Only scalar and struct destinations occur here, so a function conversion cannot make a type match. A source may be a scalar literal, a scalar parameter or a scalar field of the receiver. When the parameters after the receiver have ordinary names and functions belong to the shared fragment, expressions may also read scalar fields of borrowed structs. Operators and nested calls can combine these values. A call may use initialized receiver fields, forward borrows and change mutable scalar parameters. This rule excludes passing a field directly to a mutable parameter. When the receiver is known to be empty, a source may also construct a struct field by field from literals and scalar parameters. The arguments match the declared field types in order. All these expressions are plain operands and need no contextual list type. Validation with an assignment target agrees with validation as a value.
:::

:::readable MojoGrimoire.Soundness.InitializerInput MojoGrimoire.Soundness.InitializerValueRuns
Ordinary parameters occupy cells separate from the receiver. Each blank slot in the receiver lies under a pending path. On successful evaluation the source supplies a whole value of the target type. Among the original cells, only scalar parameter cells can change.
:::

:::readable MojoGrimoire.Soundness.InitializerSource.checked MojoGrimoire.Soundness.InitializerSource.condition
Successful validation gives this guarantee for each permitted source. For an assignment the old part is empty or has a scalar type. A condition yields a Boolean and preserves the receiver’s pending paths.
:::

```pins
MojoGrimoire.Soundness.InitializerSource 14772590971964767964

MojoGrimoire.Soundness.InitializerSource.mode 12491465066539824549

MojoGrimoire.Soundness.InitializerInput 17529618873645135688

MojoGrimoire.Soundness.InitializerValueRuns 12408713233008143788

MojoGrimoire.Soundness.InitializerSource.checked 10123422519613838072

MojoGrimoire.Soundness.InitializerSource.condition 18296383058236848562

MojoGrimoire.Soundness.InitializerSource.plain 13042598856952193220

MojoGrimoire.Soundness.InitializerSource.noConv 5926514564225020376
```
