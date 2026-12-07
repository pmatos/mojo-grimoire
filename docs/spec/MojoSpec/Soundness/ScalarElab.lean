import VersoManual
import MojoGrimoire.Soundness.ScalarElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Elaboration of scalar programs" =>

:::moduleDocs (fingerprint := "10354945111058146214")
:::

The destruction of values preserves a scalar function, and so a program of them, whose locals require no destruction.
Scalar expressions make no calls with temporary origins: a call runs a
function that returns a value, never a reference, and reads no getter
late, and its arguments are scalar expressions too. Scalar parameters own
no slot to destroy. Arithmetic, comparisons and short-circuiting keep
their operands when the function owns no slots to destroy. A call, as a
statement or inside an expression, has no operand of its own to destroy, and its
result, `None`, an integer or a Boolean, needs no destruction either.
Both passes preserve branches and loop bodies.
A hidden temporary, recognizable by its reserved name, can own a slot
even at scalar type. The final theorem states the slot condition explicitly.

:::readable MojoGrimoire.Soundness.tempExpr_scalar MojoGrimoire.Soundness.tempArgs_scalar MojoGrimoire.Soundness.scalarStmt_expr MojoGrimoire.Soundness.tempStmt_scalar MojoGrimoire.Soundness.tempBlock_scalar (fingerprint := "4610137354502265826")
The only expression statement of the scalar grammar is a call of the grammar. In a program of scalar functions, the pass that names temporary origins leaves scalar expressions, the arguments of their calls, and scalar statements unchanged, when none of their calls runs code of a struct. This holds under both branches, under loops, and for print
arguments of any length. The pass also returns its original temporary counter.
:::

:::readable MojoGrimoire.Soundness.scalar_not_late MojoGrimoire.Soundness.throughRef_scalar MojoGrimoire.Soundness.opDrops_no_owned MojoGrimoire.Soundness.out_no_drops MojoGrimoire.Soundness.elabExpr_scalar MojoGrimoire.Soundness.elabOps_scalar (fingerprint := "13899297797685668379")
A scalar operand none of whose calls runs code of a struct reads no getter late. In a program of scalar functions, a call that runs no code of a struct returns a value that needs no destruction, so assigning it to a variable destroys nothing before the store.
When the context owns no slots, no operand contributes a drop. The explicit
operation has the original syntax, and the operands of an operation or the
arguments of a call keep their order. This also covers short-circuiting operations
whose right operand might never run.
:::

:::readable MojoGrimoire.Soundness.printOps_scalar MojoGrimoire.Soundness.split_no_owned MojoGrimoire.Soundness.assign_scalar MojoGrimoire.Soundness.elabReturn_scalar MojoGrimoire.Soundness.elabStmt_scalar MojoGrimoire.Soundness.elabBlock_scalar (fingerprint := "17654250626721309331")
In a program of scalar functions, when the context owns no slots, the
destruction pass preserves every scalar statement none of whose calls runs code of a struct. It keeps print arguments in order, has nothing to destroy
before an assignment, leaves a call as it is, and keeps the value of a `return`: a variable moved out, or an operation that keeps no owned slot alive. The result extends to whole blocks as declarations
change which variables the remaining statements can see.
:::

:::readable MojoGrimoire.Soundness.ownedParams_scalar MojoGrimoire.Soundness.elabFun_scalar MojoGrimoire.Soundness.elabProgram_scalar (fingerprint := "8081539560974050279")
Scalar parameters own no slot that a drop destroys. In a program of scalar functions, a function with scalar parameters and a scalar
body whose declarations contribute no destructor-owned slots makes explicit to exactly itself, whatever its
name and result. A program of such functions, whose bodies run no code of a struct, makes explicit to exactly its original
program: the fragment leaves its structs as they are. This conclusion covers every declaration order. The slot condition matters for hand-built core terms
because Mojo's reserved temporary names can designate owned slots
even at scalar type.
:::
