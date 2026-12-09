import VersoManual
import MojoGrimoire.Check.KeepCompare
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Comparisons and operators that read the state" =>

:::moduleDocs (fingerprint := "15512557174211784883")
:::

The probes that decide whether an operand fits an operator, whether a
literal fits a type, which convention passes an operand, and which
misfit an operation reports, read the state and change nothing.

:::readable MojoGrimoire.Check.Untouched.literalFits_readonly MojoGrimoire.Check.Untouched.elemsFit_readonly MojoGrimoire.Check.Untouched.operandFit_readonly MojoGrimoire.Check.Untouched.heldCopy_readonly MojoGrimoire.Check.Untouched.keepsBefore_readonly (fingerprint := "3509666332483436494")
Deciding whether a literal and its elements fit a type, whether an operand
fits an operator, whether a value is copied while it is held, and whether
an operation keeps its operands before it reads them, reads the state.
:::

:::readable MojoGrimoire.Check.Untouched.lackingTy_candidate_readonly MojoGrimoire.Check.Untouched.lackingTy_readonly MojoGrimoire.Check.Untouched.beforeMisfit_readonly MojoGrimoire.Check.Untouched.operandMisfit_readonly MojoGrimoire.Check.Untouched.beforeByRef_readonly MojoGrimoire.Check.Untouched.byRef_readonly (fingerprint := "2050357408424379781")
Finding the type that lacks an operator, the misfit of an operand, and
whether an operand is passed by reference, reads the state.
:::

:::readable MojoGrimoire.Check.Untouched.rightParamOf_readonly MojoGrimoire.Check.Untouched.boolRhsMisfit_readonly MojoGrimoire.Check.Untouched.readsSelf_readonly MojoGrimoire.Check.Untouched.heldLeft_readonly MojoGrimoire.Check.Untouched.typedSimdLeft_readonly MojoGrimoire.Check.Untouched.leftLacks_readonly (fingerprint := "8521542881337915512")
Finding the parameter of a right operand, the misfit of a `Bool` right
operand, whether an operation reads its own left operand, holds it, or
types it as a SIMD value first, and whether the left operand lacks the
operator, read the state.
:::
