import VersoManual
import MojoGrimoire.Soundness.ScalarElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction in scalar expressions" =>

:::moduleDocs (fingerprint := "12952897099047741148")
:::

The destruction of values preserves scalar expressions when the function owns no slot to destroy; the statements of such a function are covered in the section on list locals.
Scalar expressions make no calls with temporary origins: a call runs a
function that returns a value, never a reference, and reads no getter
late, and its arguments are scalar expressions too. Arithmetic, comparisons and short-circuiting keep
their operands when the function owns no slots to destroy. A call, as a
statement or inside an expression, has no operand of its own to destroy, and its
result, `None`, an integer or a Boolean, needs no destruction either.

:::readable MojoGrimoire.Soundness.tempExpr_scalar MojoGrimoire.Soundness.tempArgs_scalar (fingerprint := "12316498773232953002")
In a program of the fragment, the pass that names temporary origins leaves scalar expressions and the arguments of their calls unchanged, when none of their calls runs code of a struct, and returns its original temporary counter.
:::

:::readable MojoGrimoire.Soundness.scalar_not_late MojoGrimoire.Soundness.throughRef_scalar MojoGrimoire.Soundness.opDrops_no_owned MojoGrimoire.Soundness.out_no_drops MojoGrimoire.Soundness.elabExpr_scalar MojoGrimoire.Soundness.elabOps_scalar (fingerprint := "12508970413308102433")
A scalar operand none of whose calls runs code of a struct reads no getter late. In a program of the fragment of list locals, a call that runs no code of a struct returns a value that needs no destruction, so assigning it to a variable destroys nothing before the store.
When the context owns no slots, no operand contributes a drop. The explicit
operation has the original syntax, and the operands of an operation or the
arguments of a call keep their order. This also covers short-circuiting operations
whose right operand might never run.
:::

:::readable MojoGrimoire.Soundness.printOps_scalar MojoGrimoire.Soundness.split_no_owned MojoGrimoire.Soundness.assign_scalar MojoGrimoire.Soundness.elabReturn_scalar (fingerprint := "13430535554204546627")
When the context owns no slots, the destruction pass keeps print arguments in order, and, in a program of the fragment, has nothing to destroy
before an assignment of a scalar expression none of whose calls runs code of a struct to a variable, and keeps the value of a `return`: a variable moved out, or an operation that keeps no owned slot alive.
:::
