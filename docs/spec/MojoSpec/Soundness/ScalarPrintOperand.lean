import VersoManual
import MojoGrimoire.Soundness.ScalarPrintOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating print used as a value" =>

:::moduleDocs (fingerprint := "7969810259256617292")
:::

In a program of the fragment, a call of the standard library's `print` used
as a value checks each of its arguments, marks it, and rechecks its places
and literals, which reads the state; success types each argument at a
printable scalar and the call at `None`.

:::readable MojoGrimoire.Soundness.printable_scalar MojoGrimoire.Soundness.printTypes MojoGrimoire.Soundness.printTypes_length MojoGrimoire.Soundness.printTypes_typed MojoGrimoire.Soundness.printTypes_scalar MojoGrimoire.Soundness.printArgReads MojoGrimoire.Soundness.printArgsReads MojoGrimoire.Soundness.printValueReads (fingerprint := "16435900207868475600")
A printable scalar type is an `Int` or a `Bool`, so each argument of `print`
has such a type in the derivation built for it: the types are as many as
the arguments, each argument has its type, and each type is an `Int` or a
`Bool`. Checking one argument of `print`, or all of them in order, reads the
state and types each at a printable scalar. When its arguments use list variables only
where the fragment allows, validating `print` used as a value checks and
marks its arguments, rechecks their places and literals,
finishes their getter loads, and types the call `None`.
:::
