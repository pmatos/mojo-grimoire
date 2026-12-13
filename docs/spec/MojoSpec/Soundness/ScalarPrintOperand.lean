import VersoManual
import MojoGrimoire.Soundness.ScalarPrintOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating print used as a value" =>

:::moduleDocs
:::

In a program of the fragment, a call of the standard library's `print` used
as a value checks each of its arguments, marks it, and rechecks its places
and literals, which reads the state; success types each argument at a
printable scalar and the call at `None`. A struct construction can supply an argument of a nested function call that returns such a scalar.

:::readable MojoGrimoire.Soundness.printable_scalar MojoGrimoire.Soundness.printTypes MojoGrimoire.Soundness.printTypes_length MojoGrimoire.Soundness.printTypes_typed MojoGrimoire.Soundness.printTypes_scalar MojoGrimoire.Soundness.printArgReads MojoGrimoire.Soundness.printArgsReads MojoGrimoire.Soundness.printValueReads
A printable scalar type is an `Int` or a `Bool`, so each argument of `print` used as a value
has such a type in the derivation built for it: the types are as many as
the arguments, each argument has its type, and each type is an `Int` or a
`Bool`. Checking one argument of `print`, or all of them in order, reads the
state and types each at a printable scalar. When its arguments use list variables only
where the fragment allows, validating `print` used as a value checks and
marks its arguments, rechecks their places and literals,
moves no literal elements, finishes their getter loads and types the call `None`.
:::

```pins
MojoGrimoire.Soundness.printable_scalar 5702807127934915467

MojoGrimoire.Soundness.printTypes 216729883093506029

MojoGrimoire.Soundness.printTypes_length 15651267393677631577

MojoGrimoire.Soundness.printTypes_typed 1138252715459708538

MojoGrimoire.Soundness.printTypes_scalar 6446770152724048348

MojoGrimoire.Soundness.printArgReads 6677621662973599775

MojoGrimoire.Soundness.printArgsReads 4364214685685502473

MojoGrimoire.Soundness.printValueReads 9315346618756591734
```
