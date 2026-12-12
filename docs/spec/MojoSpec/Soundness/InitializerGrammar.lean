import VersoManual
import MojoGrimoire.Soundness.InitializerGrammar
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Explicit initializers in the shared fragment" =>

:::moduleDocs
:::

An explicit initializer can build the receiver one field at a time or return a replacement. Membership in the fragment depends on declarations and the shape of the body. Validation determines whether each read is initialized and each exit leaves a complete value.

:::readable MojoGrimoire.Soundness.initializerPlaces MojoGrimoire.Soundness.initializerParams MojoGrimoire.Soundness.initializerExpr MojoGrimoire.Soundness.initializerBorrow MojoGrimoire.Soundness.initializerForward MojoGrimoire.Soundness.initializerActuals MojoGrimoire.Soundness.initializerArgs
The receiver and each borrowed struct parameter provide field paths. When the parameters after the receiver have ordinary names, a scalar expression may apply operators to integer and Boolean literals, scalar variables and scalar fields of these structs. For example, `self.count + right.n` may read an initialized field of the receiver and a field of the borrowed parameter `right`. Neither the receiver nor a borrowed struct name can stand for a scalar variable or a function in such an expression.

A call to an ordinary function can take scalar expressions and forwarded borrows. A borrow may name a borrowed struct parameter or one of its struct fields, such as `packet.seed`. Each such argument requires a corresponding read-only struct parameter. A struct borrow cannot come from `self` or one of its fields. A mutable argument cannot be a field. For example, `bump(x)` may change a mutable parameter `x`, while `bump(self.x)` lies outside this fragment if `bump` takes its argument by `mut`.
:::

:::readable MojoGrimoire.Soundness.initializerAtom MojoGrimoire.Soundness.initializerField MojoGrimoire.Soundness.initializerSource
An atom is a literal or scalar parameter of the destination type. A receiver field path starts at `self` and follows one or more declared fields. An assignment can use an atom, a scalar receiver field of the required type or a scalar expression as described above. While the receiver is known to be empty, it can also fill a struct field by fieldwise construction from atoms. The constructed type must have fieldwise initialization and no explicit initializer. Each argument must match its field in declaration order.
:::

:::readable MojoGrimoire.Soundness.initializerBlock
Assignments can target a mutable scalar parameter or a field of the receiver. Writing a parameter preserves the guarantee that the receiver is empty. Writing a field ends that guarantee. Both arms of an `if` inherit it, but it does not hold after the join, inside a loop or after a loop.

A return can be bare, copy `self` or a borrowed parameter of the same type, or construct the same struct recursively. A recursive construction requires ordinary names for the parameters after the receiver. It may pass scalar expressions and forward borrows under the same restrictions as a call to an ordinary function. Statements after a return still belong to the grammar.
:::

:::readable MojoGrimoire.Soundness.initializerEligible MojoGrimoire.Soundness.initializerEligible_parts
The initializer is named `__init__`. Its first parameter is `out self` of the enclosing struct type. Each further parameter is a scalar or a borrowed struct. At the start of the body, the receiver is empty if the struct has fields. A struct with no fields is already whole.
:::

```pins
MojoGrimoire.Soundness.initializerPlaces 17896488329635682267

MojoGrimoire.Soundness.initializerParams 13998307051187128038

MojoGrimoire.Soundness.initializerExpr 6323762564447130979

MojoGrimoire.Soundness.initializerBorrow 4328377557941219809

MojoGrimoire.Soundness.initializerForward 16636981958994704491

MojoGrimoire.Soundness.initializerActuals 11955453832026361310

MojoGrimoire.Soundness.initializerArgs 15884406932274788142

MojoGrimoire.Soundness.initializerAtom 12229532081804257444

MojoGrimoire.Soundness.initializerField 17169418904280608532

MojoGrimoire.Soundness.initializerSource 10288652888443273407

MojoGrimoire.Soundness.initializerBlock 1423069163430014538

MojoGrimoire.Soundness.initializerEligible 16716161002613219425

MojoGrimoire.Soundness.initializerEligible_parts 15247062483526553512
```
