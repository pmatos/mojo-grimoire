import VersoManual
import MojoGrimoire.Check.ElaborationAcceptedMethod
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Last-use preservation for methods" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.CallInput.methodArgLocs_state MojoGrimoire.Check.CallInput.after_storage MojoGrimoire.Check.CallInput.method_inputs MojoGrimoire.Check.CallInput.method_input_state
Finding the locations that a method's arguments pass, a generic index among them, leaves the state unchanged, and what follows a
method call changes no storage. Successful reachable flow validation of a method on directly named non-alias variables requires the receiver and every argument to be whole and readable. The receiver’s type selects the declaration. All accepted parameter conventions and result origins are covered, including mutable self and reference returns.
:::

:::readable MojoGrimoire.Check.CallInput.accepted_method
Under the same whole-slot and ownership conditions as a free call, its actual last-use destructions preserve the method’s accepted result type. The entry binding and the surrounding type declarations must agree on the receiver type. Its argument locations may repeat, including the receiver, whenever that call is accepted. The claim covers calls without an in-place replacement target.
:::

```pins
MojoGrimoire.Check.CallInput.method_inputs 8660847491605047567

MojoGrimoire.Check.CallInput.method_input_state 6044765137374862006

MojoGrimoire.Check.CallInput.methodArgLocs_state 2525585650616845730

MojoGrimoire.Check.CallInput.accepted_method 1351747366432891390

MojoGrimoire.Check.CallInput.after_storage 16913091429172748357
```
