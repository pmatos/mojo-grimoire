import VersoManual
import MojoGrimoire.Check.ElaborationTypeRef
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "References to calls with destructions" =>

:::moduleDocs (fingerprint := "16009109074571860131")
:::

:::readable MojoGrimoire.Check.TypeCleanup.refCall_withDropsOf MojoGrimoire.Check.TypeCleanup.locOf_withDropsOf MojoGrimoire.Check.TypeCleanup.tempOrigin_withDropsOf MojoGrimoire.Check.TypeCleanup.refSubscripts_withDropsOf (fingerprint := "3707821584392903562")
A call with destructions around it is a reference exactly when the call is one. It has the call's origins and mutability, it may point into a temporary exactly when the call may, and it is subscripted as the call is.
:::

:::readable MojoGrimoire.Check.TypeCleanup.refTarget_call MojoGrimoire.Check.TypeCleanup.withDropsOf_notPlace (fingerprint := "10760008817893532700")
The target of a reference that is no place must be a call that returns a reference, which is then checked by reference and located. A call with destructions around it is no place.
:::

:::readable MojoGrimoire.Check.TypeCleanup.refLocated_wrapped MojoGrimoire.Check.TypeCleanup.refTarget_wrapped (fingerprint := "15162750966465160465")
Take a reference whose target is a call, accepted in a quiet state outside instantiation. Suppose the call's borrowed arguments survive the destructions before it, and the destructions after it are of destructible places. Then the same call with those destructions around it is accepted as the target too. It has the same type, origins and mutability, and the destructions keep the shape of the state.
:::

:::readable MojoGrimoire.Check.TypeCleanup.throughTemp_agrees MojoGrimoire.Check.TypeCleanup.tempOrigin_agrees MojoGrimoire.Check.TypeCleanup.tempArgs_agrees (fingerprint := "1118477249609930157")
Whether an operand may point into a temporary agrees in two states of the same shape. That holds for a place reached through a reference bound to one, and for a call with such an argument at any depth.
:::

:::readable MojoGrimoire.Check.TypeCleanup.subscriptView MojoGrimoire.Check.TypeCleanup.Same.subscripted MojoGrimoire.Check.TypeCleanup.subscriptView_run MojoGrimoire.Check.TypeCleanup.refSubscripts_agrees (fingerprint := "4945470822240652483")
A subscript sees each binding with its access as subscripted. Two states of the same shape stay of the same shape when seen so. So whether a reference is subscripted as one that may change agrees in them.
:::

:::readable MojoGrimoire.Check.TypeCleanup.typedFirst_throw MojoGrimoire.Check.TypeCleanup.refDecl_wrapped (fingerprint := "6022136095548115001")
A failure checked after typing a value still fails, so a binding whose name is already bound is never accepted. Take a `ref` binding to a call that is accepted under the conditions above. The binding to the call with destructions around it is accepted too, and it keeps the shape of the state that the first binding leaves.
:::
