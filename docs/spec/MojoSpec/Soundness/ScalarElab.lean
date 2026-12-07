import VersoManual
import MojoGrimoire.Soundness.ScalarElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction in scalar expressions" =>

:::moduleDocs (fingerprint := "1616218230294156113")
:::

The destruction of values preserves scalar expressions when the function owns no slot to destroy; the statements of such a function are covered in the section on list locals.
Scalar expressions make no calls with temporary origins: a call runs a
function that returns a value, never a reference, and reads no getter
late, and its arguments are scalar expressions too. Arithmetic, comparisons and short-circuiting keep
their operands when the function owns no slots to destroy. A call, as a
statement or inside an expression, has no operand of its own to destroy, and its
result, `None`, an integer or a Boolean, needs no destruction either.

:::readable MojoGrimoire.Soundness.tempExpr_scalar MojoGrimoire.Soundness.tempArgs_scalar (fingerprint := "2421882452004204709")
In a program of the fragment, the pass that names temporary origins leaves scalar expressions and the arguments of their calls unchanged, and returns its original temporary counter.
:::

:::readable MojoGrimoire.Soundness.scalar_not_late MojoGrimoire.Soundness.throughRef_scalar MojoGrimoire.Soundness.opDrops_no_owned MojoGrimoire.Soundness.out_no_drops MojoGrimoire.Soundness.elabExpr_scalar MojoGrimoire.Soundness.elabOps_scalar (fingerprint := "17654863844122386063")
In a program with no structs, a scalar operand reads no getter late. In a program of the fragment, a call returns a value that needs no destruction, so assigning it to a variable destroys nothing before the store.
When the context owns no slots, no operand contributes a drop. The explicit
operation has the original syntax, and the operands of an operation or the
arguments of a call keep their order. This also covers short-circuiting operations
whose right operand might never run.
:::

:::readable MojoGrimoire.Soundness.printOps_scalar MojoGrimoire.Soundness.split_no_owned MojoGrimoire.Soundness.assign_scalar MojoGrimoire.Soundness.elabReturn_scalar (fingerprint := "18305441159194725575")
When the context owns no slots, the destruction pass keeps print arguments in order, and, in a program of the fragment, has nothing to destroy
before an assignment of a scalar expression to a variable, and keeps the value of a `return`: a variable moved out, or an operation that keeps no owned slot alive.
:::
