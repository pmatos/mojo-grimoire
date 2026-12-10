import VersoManual
import MojoGrimoire.Check.ListMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The validity of list method calls" =>

:::moduleDocs (fingerprint := "7236493332631685305")
:::

A scalar list local supplies the receiver of `append` and `pop`. The receiver is accessed mutably and any argument is validated in its declared convention.

:::readable MojoGrimoire.Check.checkExprAs_methodVar MojoGrimoire.Check.checkExprAs_listRoot MojoGrimoire.Check.methodCall_listRoot MojoGrimoire.Check.checkExprAs_methodVarMissing (fingerprint := "8471640679868311667")
A named receiver has no indices of its own. Its list type determines the signature, and an absent receiver is an unknown variable. A list method is no operator method, and when no argument is a transfer or a wrapped literal, passing the arguments moves nothing and needs no destruction of a literal.
:::

:::readable MojoGrimoire.Check.changedArgs_readOwned MojoGrimoire.Check.checkConstructed_listMethodRoot (fingerprint := "898800542288894103")
The call may change its list receiver. A read or owned argument contributes no additional mutable place. When the receiver is the only argument that the call changes or borrows, assigning the result to an ordinary local needs no construction-place change.
:::

:::readable MojoGrimoire.Check.tempOrigin_listMethod MojoGrimoire.Check.checkSimple_methodExpr MojoGrimoire.Check.checkExprAs_methodRootModes MojoGrimoire.Check.checkInitValue_method (fingerprint := "16488967740796517305")
A list method has no temporary reference origin. Evaluating it as a statement or using its scalar result as an assigned value keeps those type and receiver rules.
:::
