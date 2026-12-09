import VersoManual
import MojoGrimoire.Check.ElaborationAcceptedCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Last-use preservation for free calls" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.CallInput.call_input_state
On a reachable path, if a free call on directly named non-alias variables passes flow validation, every input is initialized and readable at the end of the original call. A mutable argument can have invalidated other references. This holds for every accepted parameter convention and for either a value or a reference result.
:::

:::readable MojoGrimoire.Check.CallInput.accepted_call
Such a call also passes flow validation with its actual last-use destructions and gives the same result type. Each named argument must denote its own whole slot. The owned-slot order must be distinct and agree with the variables’ actual ownership. The claim uses the same declarations, the same incoming state and no in-place replacement target. It applies at statement top and within an expression, and consumes exactly the roots its resulting expression releases.
:::

```pins
MojoGrimoire.Check.CallInput.call_input_state 21938752765850519

MojoGrimoire.Check.CallInput.accepted_call 17581497361435856725
```
