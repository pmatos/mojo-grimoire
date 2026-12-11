import VersoManual
import MojoGrimoire.Check.ElaborationEmptyBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validity of empty functions and methods" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.empty_verdict MojoGrimoire.Check.FunctionExitPreservation.validTy_names
With ordinary parameters and a value result, an empty body is valid at its end after the signature is accepted. A declared non-void result reports a missing return. Which types are admissible in a signature depends only on the struct names in the program.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.checkBody_empty_elabProgram MojoGrimoire.Check.FunctionExitPreservation.checkFun_empty MojoGrimoire.Check.FunctionExitPreservation.checkMethod_empty
Making ownership explicit in the entire program gives each empty value-returning function and method exactly its original verdict when its parameters use ordinary conventions. This includes the names and types of parameters, operator arity, the method receiver, convention errors and the missing return when a result is required.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.good_origin
A successful ordinary-function or method signature excludes output parameters. An empty body that is accepted without a missing return cannot have a reference origin. A void result forbids one, and any other declared result requires a return.
:::

:::readable MojoGrimoire.Check.FunctionExitPreservation.checkFun_accepted_empty MojoGrimoire.Check.FunctionExitPreservation.checkMethod_accepted_empty
If an empty free function or method is accepted with no missing return, its explicit form in the program with ownership operations is accepted with exactly the same instantiation events. The original successful verdict already supplies the required parameter and origin facts, and its parameters are ordinary: none is `out`. The rule covers any number of managed arguments, including mixtures of owned, mutable and borrowed values.
:::

```pins
MojoGrimoire.Check.FunctionExitPreservation.empty_verdict 14480603980393517042

MojoGrimoire.Check.FunctionExitPreservation.validTy_names 4121740135622896132

MojoGrimoire.Check.FunctionExitPreservation.checkBody_empty_elabProgram 1277290546387230241

MojoGrimoire.Check.FunctionExitPreservation.checkFun_empty 15080180471952103583

MojoGrimoire.Check.FunctionExitPreservation.checkMethod_empty 4669824521523483775

MojoGrimoire.Check.FunctionExitPreservation.good_origin 4734986427349055472

MojoGrimoire.Check.FunctionExitPreservation.checkFun_accepted_empty 10870515655491960660

MojoGrimoire.Check.FunctionExitPreservation.checkMethod_accepted_empty 12070181163653282711
```
