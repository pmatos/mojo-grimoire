import VersoManual
import MojoGrimoire.Soundness.ScalarElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Elaboration of scalar programs" =>

:::moduleDocs (fingerprint := "17305825451258999876")
:::

The destruction of values preserves a parameterless scalar function, and so a program of them, whose locals require no destruction.
Scalar expressions make no calls with temporary origins: a call with no
arguments runs a function that returns a value, never a reference, and
reads no getter late. Arithmetic, comparisons and short-circuiting keep
their operands when the function owns no slots to destroy. A call, as a
statement or inside an expression, has no operand to destroy, and its
result, `None`, an integer or a Boolean, needs no destruction either.
Both passes preserve branches and loop bodies.
A hidden temporary, recognizable by its reserved name, can own a slot
even at scalar type. The final theorem states the slot condition explicitly.

:::readable MojoGrimoire.Soundness.tempExpr_scalar MojoGrimoire.Soundness.tempArgs_scalar MojoGrimoire.Soundness.scalarStmt_expr MojoGrimoire.Soundness.tempStmt_scalar MojoGrimoire.Soundness.tempBlock_scalar (fingerprint := "7415461244440275336")
The only expression statement of the scalar grammar calls a function with no
arguments. The pass that names temporary origins leaves scalar expressions and statements
unchanged. This holds under both branches, under loops, and for print
arguments of any length. The pass also returns its original temporary counter.
:::

:::readable MojoGrimoire.Soundness.scalar_not_late MojoGrimoire.Soundness.throughRef_scalar MojoGrimoire.Soundness.opDrops_no_owned MojoGrimoire.Soundness.out_no_drops MojoGrimoire.Soundness.elabExpr_scalar (fingerprint := "14018611705070894136")
In a program with no structs, a scalar operand reads no getter late. In a program of scalar functions, a call returns a value that needs no destruction, so assigning it to a variable destroys nothing before the store.
When the context owns no slots, no operand contributes a drop. The explicit
operation has the original syntax. This also covers short-circuiting operations
whose right operand might never run.
:::

:::readable MojoGrimoire.Soundness.printOps_scalar MojoGrimoire.Soundness.split_no_owned MojoGrimoire.Soundness.assign_scalar MojoGrimoire.Soundness.elabReturn_scalar MojoGrimoire.Soundness.elabStmt_scalar MojoGrimoire.Soundness.elabBlock_scalar (fingerprint := "571047400652087711")
In a program of scalar functions, when the context owns no slots, the
destruction pass preserves every scalar statement. It keeps print arguments in order, has nothing to destroy
before an assignment, leaves a call with no arguments as it is, and keeps the value of a `return`: a variable moved out, or an operation that keeps no owned slot alive. The result extends to whole blocks as declarations
change which variables the remaining statements can see.
:::

:::readable MojoGrimoire.Soundness.elabFun_scalar MojoGrimoire.Soundness.elabProgram_scalar (fingerprint := "1053095924407281632")
In a program of scalar functions, a parameterless function with a scalar
body whose declarations contribute no destructor-owned slots makes explicit to exactly itself, whatever its
name and result. A program of such functions makes explicit to exactly its original
program. This conclusion covers every declaration order. The slot condition matters for hand-built core terms
because Mojo's reserved temporary names can designate owned slots
even at scalar type.
:::
