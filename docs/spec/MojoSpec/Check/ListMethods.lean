import VersoManual
import MojoGrimoire.Check.ListMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The validity of list method calls" =>

:::moduleDocs
:::

A scalar list local supplies the receiver of `append` and `pop`. The receiver is accessed mutably and any argument is validated in its declared convention.

:::readable MojoGrimoire.Check.checkExprAs_methodVar MojoGrimoire.Check.checkExprAs_listRoot MojoGrimoire.Check.methodCall_listRoot MojoGrimoire.Check.checkExprAs_methodVarMissing
A named receiver has no indices of its own. Its list type determines the signature, and an absent receiver is an unknown variable. A list method is no operator method, and when no argument is a transfer or a wrapped literal, passing the arguments moves nothing and needs no destruction of a literal.
:::

:::readable MojoGrimoire.Check.changedArgs_readOwned MojoGrimoire.Check.checkConstructed_listMethodRoot
The call may change its list receiver. A read or owned argument contributes no additional mutable place. When the receiver is the only argument that the call changes or borrows, assigning the result to an ordinary local needs no construction-place change.
:::

:::readable MojoGrimoire.Check.checkExprAs_listEffect MojoGrimoire.Check.tempOrigin_listMethod MojoGrimoire.Check.checkSimple_methodExpr MojoGrimoire.Check.checkExprAs_methodRootModes
A list method has no temporary reference origin. Evaluating it as a statement or using its scalar result as an assigned value keeps those type and receiver rules.
A method call in an expression statement chooses whether to check by
reference from its result origin. The list methods have no consumed
result origin, so this choice leaves their typing unchanged.
:::

```pins
MojoGrimoire.Check.checkExprAs_listEffect 7536435465972981012

MojoGrimoire.Check.checkExprAs_methodVar 11477893629700217669

MojoGrimoire.Check.checkExprAs_listRoot 4445703453732371331

MojoGrimoire.Check.methodCall_listRoot 12434535566555769793

MojoGrimoire.Check.checkExprAs_methodVarMissing 16797552617697756671

MojoGrimoire.Check.changedArgs_readOwned 14852974911165842983

MojoGrimoire.Check.checkConstructed_listMethodRoot 2954792471304955895

MojoGrimoire.Check.tempOrigin_listMethod 10018869064610743744

MojoGrimoire.Check.checkSimple_methodExpr 12136593047554209255

MojoGrimoire.Check.checkExprAs_methodRootModes 918870052524084229
```
