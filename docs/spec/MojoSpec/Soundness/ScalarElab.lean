import VersoManual
import MojoGrimoire.Soundness.ScalarElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction in scalar expressions" =>

:::moduleDocs (fingerprint := "7888194653384199259")
:::

The destruction of values preserves scalar expressions when the function owns no slot to destroy; the statements of such a function are covered in the section on list locals.
Scalar expressions make no calls with temporary origins: a call runs a
function that returns a value, never a reference, and reads no getter
late, and its arguments are scalar expressions too. Arithmetic, comparisons and short-circuiting keep
their operands when the function owns no slots to destroy. A call, as a
statement or inside an expression, has no operand of its own to destroy, and its
result, `None`, an integer or a Boolean, needs no destruction either.

:::readable MojoGrimoire.Soundness.tempExpr_scalar MojoGrimoire.Soundness.tempArgs_scalar (fingerprint := "4135013636058797443")
In a program of the fragment, the pass that names temporary origins leaves scalar expressions and the arguments of their calls unchanged, when none of their calls runs code of a struct, and returns its original temporary counter.
:::

:::readable MojoGrimoire.Soundness.scalar_not_late MojoGrimoire.Soundness.opDrops_no_owned MojoGrimoire.Soundness.out_no_drops MojoGrimoire.Soundness.elabExpr_scalar MojoGrimoire.Soundness.elabOps_scalar (fingerprint := "3625744534594801736")
A scalar operand none of whose calls runs code of a struct reads no getter late.
When the context owns no slots, no operand contributes a drop. The explicit
operation has the original syntax, and the operands of an operation or the
arguments of a call keep their order. This also covers short-circuiting operations
whose right operand might never run.
:::

:::readable MojoGrimoire.Soundness.split_no_owned (fingerprint := "16236112618434586308")
When the context owns no slots, an assignment has nothing to destroy before its store.
:::
