import VersoManual
import MojoGrimoire.Soundness.InitializerGrammar
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Explicit initializers in the shared fragment" =>

:::moduleDocs
:::

An explicit initializer can build the receiver one field at a time or return a replacement. Membership in the fragment depends on declarations and the shape of the body. Validation determines whether each read is initialized and each exit leaves a complete value.

:::readable MojoGrimoire.Soundness.initializerScalars MojoGrimoire.Soundness.initializerActuals MojoGrimoire.Soundness.initializerExpr MojoGrimoire.Soundness.initializerArgs
When all parameters after the receiver are scalars with ordinary names, a scalar expression may combine integer and Boolean literals, variables other than `self`, and scalar fields of `self`. It may use operators and call ordinary functions of the program with expressions of the same kind. A mutable argument cannot be a field. For example, `bump(x)` may change a mutable parameter `x`, while `bump(self.x)` lies outside this fragment if `bump` takes its argument by `mut`.
:::

:::readable MojoGrimoire.Soundness.initializerAtom MojoGrimoire.Soundness.initializerField MojoGrimoire.Soundness.initializerSource
An atom is a literal or scalar parameter of the destination type. A field path starts at `self` and follows one or more declared fields. Even with borrowed struct parameters, an initializer can read atoms and scalar fields of the required type. While the receiver is known to be empty, it can also fill a struct field by fieldwise construction from atoms. The constructed type must have fieldwise initialization and no explicit initializer. Each argument must match its field in declaration order.
:::

:::readable MojoGrimoire.Soundness.initializerBlock
Assignments can target a mutable scalar parameter or a field of the receiver. Writing a parameter preserves the guarantee that the receiver is empty. Writing a field ends that guarantee. Both arms of an `if` inherit it, but it does not hold after the join, inside a loop or after a loop.

A return can be bare, copy `self` or a borrowed parameter of the same type, or construct the same struct recursively. A recursive construction requires scalar parameters with ordinary names and follows the same argument restrictions as a scalar call. Statements after a return still belong to the grammar.
:::

:::readable MojoGrimoire.Soundness.initializerEligible MojoGrimoire.Soundness.initializerEligible_parts
The initializer is named `__init__`. Its first parameter is `out self` of the enclosing struct type. Each further parameter is a scalar or a borrowed struct. At the start of the body, the receiver is empty if the struct has fields. A struct with no fields is already whole.
:::

```pins

MojoGrimoire.Soundness.initializerScalars 5838846360456760461

MojoGrimoire.Soundness.initializerActuals 18304945613319154109

MojoGrimoire.Soundness.initializerExpr 12411096533597661245

MojoGrimoire.Soundness.initializerArgs 13822617968530775511

MojoGrimoire.Soundness.initializerAtom 5485056912989998864

MojoGrimoire.Soundness.initializerField 16656006814621497683

MojoGrimoire.Soundness.initializerSource 14681953831764627187

MojoGrimoire.Soundness.initializerBlock 10694775078681434020

MojoGrimoire.Soundness.initializerEligible 16716161002613219425

MojoGrimoire.Soundness.initializerEligible_parts 15247062483526553512
```
