import VersoManual
import MojoGrimoire.Check.ElaborationDropOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The form type of a wrapped operand" =>

:::moduleDocs
:::

The type of an operand found from its form, without checking it, looks through releases and reads only the declared types of places and whether a variable hides a function. At an expression and at a wrapping of it, in two states of the same shape, it gives the same result, a failure included, and changes neither state.

:::readable MojoGrimoire.Check.TypeCleanup.Mirror MojoGrimoire.Check.TypeCleanup.Mirror.pure MojoGrimoire.Check.TypeCleanup.Mirror.bind MojoGrimoire.Check.TypeCleanup.Mirror.ite
*Definition: mirroring.* A check mirrors another from two states when it gives the same result, a failure included, and neither changes its state. Returning a value mirrors itself, and mirroring composes along a sequence and a branch on the same condition.
:::

:::readable MojoGrimoire.Check.TypeCleanup.mirror_placeTy
Typing places that are equal once erased mirrors in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.form_withDropsOf MojoGrimoire.Check.TypeCleanup.WrapsList.length MojoGrimoire.Check.TypeCleanup.mirror_hidden
The form type looks through releases, a wrapping of a list of operands has its length, and a branch on whether a variable hides a name mirrors in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.testResultTy_wraps MojoGrimoire.Check.TypeCleanup.mirror_form MojoGrimoire.Check.TypeCleanup.mirror_inner MojoGrimoire.Check.TypeCleanup.mirror_same
The form type of a wrapping, of an inner operand, and the check that the forms of a list's elements give one type, mirror those of what they wrap; so does the type of a test's inversion.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_operandTy MojoGrimoire.Check.TypeCleanup.operandTy_never MojoGrimoire.Check.TypeCleanup.tracks_operandTy
The type of an operand found from its form follows at a wrapping of it in two states of the same shape. It never fails, since a failure is no type, so it tracks too.
:::

:::readable MojoGrimoire.Check.TypeCleanup.mirror_lacked
The rule of a member that a struct's name lacks mirrors itself at a wrapping of a place.
:::

```pins
MojoGrimoire.Check.TypeCleanup.Mirror 5717278536303011263

MojoGrimoire.Check.TypeCleanup.Mirror.pure 16554012216286762581

MojoGrimoire.Check.TypeCleanup.Mirror.bind 13261521860419237780

MojoGrimoire.Check.TypeCleanup.Mirror.ite 16110521374743626735

MojoGrimoire.Check.TypeCleanup.mirror_placeTy 11212916524521155689

MojoGrimoire.Check.TypeCleanup.form_withDropsOf 6370295611646146519

MojoGrimoire.Check.TypeCleanup.WrapsList.length 11629990855295224660

MojoGrimoire.Check.TypeCleanup.mirror_hidden 9415622856528602764

MojoGrimoire.Check.TypeCleanup.mirror_form 12887433827380692637

MojoGrimoire.Check.TypeCleanup.mirror_inner 6175830835315071195

MojoGrimoire.Check.TypeCleanup.mirror_same 10983162300074475903

MojoGrimoire.Check.TypeCleanup.follows_operandTy 18059814270238961834

MojoGrimoire.Check.TypeCleanup.operandTy_never 8285273945563394761

MojoGrimoire.Check.TypeCleanup.tracks_operandTy 16975407291743954835

MojoGrimoire.Check.TypeCleanup.testResultTy_wraps 10899128031722909195

MojoGrimoire.Check.TypeCleanup.mirror_lacked 14922305467295385251
```
