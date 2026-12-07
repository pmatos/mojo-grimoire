import VersoManual
import MojoGrimoire.Check.ElaborationDropUnary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Wrapped unary operations" =>

:::moduleDocs (fingerprint := "17388419077229409351")
:::

Releases around an operation that is neither a call nor a binary operation run after the operation, those before its call included, and in a quiet state outside instantiation they keep the shape when the places are destructible; a failure of the operation is a failure of the wrapped one. Inside, a unary operation's misfit comes from its operand's form, and a wrapped operand is a test by `__bool__` exactly where the operand is one, so the check of the test's result agrees.

:::readable MojoGrimoire.Check.TypeCleanup.cleanup_plain MojoGrimoire.Check.TypeCleanup.follows_wrapped MojoGrimoire.Check.TypeCleanup.tracks_wrapped (fingerprint := "13173858289146489115")
The releases around an operation that is neither a call nor a method call run once the operation is checked, before-call ones first. Such an operation, when it is not a binary operation either, with releases follows the source when the unwrapped operation does, whatever it is told about loading late, and its releases are destructible, and it tracks the source when the unwrapped operation does.
:::

:::readable MojoGrimoire.Check.TypeCleanup.rejectAfter_fails MojoGrimoire.Check.TypeCleanup.tracks_rejectMisfit MojoGrimoire.Check.TypeCleanup.follows_folded MojoGrimoire.Check.TypeCleanup.tracks_folded (fingerprint := "4760420490711426754")
A rejection after typing always fails, so a rejection by a misfit tracks itself whatever typing precedes it, and so does the rejection of a folded test, in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.boolTest_wraps MojoGrimoire.Check.TypeCleanup.methodUnary_wraps (fingerprint := "13930006868925343824")
A wrapping is a test by `__bool__` exactly where the expression it wraps is, so the type of a unary operation on a wrapping is that on the expression, a rejection included.
:::

:::readable MojoGrimoire.Check.TypeCleanup.unary_step (fingerprint := "5991620944630802597")
A unary operation, wrapped or not, tracks its source when the induction holds below its measure and the releases of the wrapping are destructible.
:::
