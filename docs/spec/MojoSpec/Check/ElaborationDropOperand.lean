import VersoManual
import MojoGrimoire.Check.ElaborationDropOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The form type of a wrapped operand" =>

:::moduleDocs (fingerprint := "14470248924686725837")
:::

The type of an operand found from its form, without checking it, looks through releases and reads only the declared types of places and whether a variable hides a function. At an expression and at a wrapping of it, in two states of the same shape, it gives the same result, a failure included, and changes neither state.

:::readable MojoGrimoire.Check.TypeCleanup.Mirror MojoGrimoire.Check.TypeCleanup.Mirror.pure MojoGrimoire.Check.TypeCleanup.Mirror.bind MojoGrimoire.Check.TypeCleanup.Mirror.ite (fingerprint := "14970083785261730458")
*Definition: mirroring.* A check mirrors another from two states when it gives the same result, a failure included, and neither changes its state. Returning a value mirrors itself, and mirroring composes along a sequence and a branch on the same condition.
:::

:::readable MojoGrimoire.Check.TypeCleanup.mirror_placeTy (fingerprint := "11212916524521155689")
Typing places that are equal once erased mirrors in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.form_withDropsOf MojoGrimoire.Check.TypeCleanup.WrapsList.length MojoGrimoire.Check.TypeCleanup.mirror_hidden (fingerprint := "16481089305978771371")
The form type looks through releases, a wrapping of a list of operands has its length, and a branch on whether a variable hides a name mirrors in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.testResultTy_wraps MojoGrimoire.Check.TypeCleanup.mirror_form MojoGrimoire.Check.TypeCleanup.mirror_inner MojoGrimoire.Check.TypeCleanup.mirror_same (fingerprint := "11081173874553253253")
The form type of a wrapping, of an inner operand, and the check that the forms of a list's elements give one type, mirror those of what they wrap; so does the type of a test's inversion.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_operandTy MojoGrimoire.Check.TypeCleanup.operandTy_never MojoGrimoire.Check.TypeCleanup.tracks_operandTy (fingerprint := "14656773070768199688")
The type of an operand found from its form follows at a wrapping of it in two states of the same shape. It never fails, since a failure is no type, so it tracks too.
:::
