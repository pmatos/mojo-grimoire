import VersoManual
import MojoGrimoire.Check.KeepCompare
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Comparisons and operators that read the state" =>

:::moduleDocs
:::

The probes that decide whether an operand fits an operator, whether a
literal fits a type, which convention passes an operand, and which
misfit an operation reports, read the state and change nothing.

:::readable MojoGrimoire.Check.Untouched.literalFits_readonly MojoGrimoire.Check.Untouched.elemsFit_readonly MojoGrimoire.Check.Untouched.operandFit_readonly MojoGrimoire.Check.Untouched.heldCopy_readonly MojoGrimoire.Check.Untouched.keepsBefore_readonly
Deciding whether a literal and its elements fit a type, whether an operand
fits an operator, whether a value is copied while it is held, and whether
an operation keeps its operands before it reads them, reads the state.
:::

:::readable MojoGrimoire.Check.Untouched.lackingTy_candidate_readonly MojoGrimoire.Check.Untouched.lackingTy_readonly MojoGrimoire.Check.Untouched.beforeMisfit_readonly MojoGrimoire.Check.Untouched.operandMisfit_readonly MojoGrimoire.Check.Untouched.beforeByRef_readonly MojoGrimoire.Check.Untouched.byRef_readonly
Finding the type that lacks an operator, the misfit of an operand, and
whether an operand is passed by reference, reads the state.
:::

:::readable MojoGrimoire.Check.Untouched.rightParamOf_readonly MojoGrimoire.Check.Untouched.boolConversion_readonly MojoGrimoire.Check.Untouched.boolLhsMisfit_readonly MojoGrimoire.Check.Untouched.boolRhsMisfit_readonly MojoGrimoire.Check.Untouched.readsSelf_readonly MojoGrimoire.Check.Untouched.heldLeft_readonly MojoGrimoire.Check.Untouched.leftLacks_readonly
Finding the parameter of a right operand, the misfit of a literal
expected to initialize a `Bool` on either side of a comparison,
whether an operation reads its own left operand or holds it,
and whether the left operand lacks the operator, read the state.
:::

```pins
MojoGrimoire.Check.Untouched.literalFits_readonly 4991850770481925619

MojoGrimoire.Check.Untouched.elemsFit_readonly 12069216337665163304

MojoGrimoire.Check.Untouched.operandFit_readonly 16278117723666404407

MojoGrimoire.Check.Untouched.heldCopy_readonly 4842889259766159634

MojoGrimoire.Check.Untouched.keepsBefore_readonly 11260298456628720567

MojoGrimoire.Check.Untouched.lackingTy_candidate_readonly 205987372237451744

MojoGrimoire.Check.Untouched.lackingTy_readonly 538509409148161685

MojoGrimoire.Check.Untouched.beforeMisfit_readonly 11061859633048860874

MojoGrimoire.Check.Untouched.operandMisfit_readonly 13691263919730983726

MojoGrimoire.Check.Untouched.beforeByRef_readonly 12361929899396061353

MojoGrimoire.Check.Untouched.byRef_readonly 4429761147737432066

MojoGrimoire.Check.Untouched.rightParamOf_readonly 15445625034626759970

MojoGrimoire.Check.Untouched.boolConversion_readonly 1192487503266117948

MojoGrimoire.Check.Untouched.boolLhsMisfit_readonly 5484606558276316149

MojoGrimoire.Check.Untouched.boolRhsMisfit_readonly 14374055794971057834

MojoGrimoire.Check.Untouched.readsSelf_readonly 5065837119266600308

MojoGrimoire.Check.Untouched.heldLeft_readonly 7624391162956855515

MojoGrimoire.Check.Untouched.leftLacks_readonly 10119642372123188933
```
