import VersoManual
import MojoGrimoire.Check.ElaborationDropUnary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Wrapped unary operations" =>

:::moduleDocs (fingerprint := "15202529355310087855")
:::

Releases around an operation that is neither a call nor a binary operation run after the operation, those before its call included, and in a quiet state outside instantiation they keep the shape when the places are destructible. Inside, a unary operation's misfit comes from its operand's form, and a wrapped operand is a test by `__bool__` only where the operand is one, so the check of the test's result passes where the source's does.

:::readable MojoGrimoire.Check.TypeCleanup.cleanup_plain MojoGrimoire.Check.TypeCleanup.follows_wrapped (fingerprint := "1982990246772376984")
The releases around an operation that is neither a call nor a method call run once the operation is checked, before-call ones first. Such an operation, when it is not a binary operation either, with releases follows the source when the unwrapped operation does, whatever it is told about loading late, and its releases are destructible.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_rejectMisfit MojoGrimoire.Check.TypeCleanup.follows_folded (fingerprint := "4494025105981615751")
A rejection by a misfit follows itself whatever typing precedes it, and so does the rejection of a folded test, in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.boolTest_wraps MojoGrimoire.Check.TypeCleanup.methodUnary_wraps (fingerprint := "11387996921546174905")
A wrapping is a test by `__bool__` only where the expression it wraps is, so the type of a unary operation on a wrapping is that on the expression wherever the latter is accepted.
:::

:::readable MojoGrimoire.Check.TypeCleanup.unary_step (fingerprint := "4078968594453038726")
A unary operation, wrapped or not, follows its source when the induction holds below its measure and the releases of the wrapping are destructible.
:::
