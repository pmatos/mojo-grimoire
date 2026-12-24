import VersoManual
import MojoGrimoire.Check.OwnedOrigin
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.OwnedOrigin` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A `var` parameter in an origin: readable blocks" =>

:::moduleDocs
:::

A function may return a reference whose origin names a parameter passed
`var`. The call consumes the argument. For a transfer the reference points to the
place $`p` of an argument $`p\,\hat{}` or to an array element reached
through $`p`. That place is uninitialized after the call until it is
assigned again. Binding the reference with `ref`, or
calling the function as a statement, reads nothing. Reading the call's
value reads the consumed argument, and so does reading the binding while
$`p` is still uninitialized.

:::readable MojoGrimoire.Check.Signature.ownedOrigin MojoGrimoire.Check.Signature.liveRef
*Definition: an origin of a `var` parameter.* A signature's origin names a
parameter passed `var` when one of its parameters, its receiver included,
is passed `var` and named there. A reference that a call returns stays
live once the call returns when its origin names no such parameter.
:::

:::readable MojoGrimoire.Check.ownedArgs MojoGrimoire.Check.ownedTemp MojoGrimoire.Check.deadUse
*Rule: a use of a consumed argument.* Each argument passed to a `var`
parameter that the origin names gives the reference a place: $`p` for an
argument $`p\,\hat{}`, a fresh location for a temporary. The call
destroys the temporary at its return. A read of the consumed value is
`uninitializedUse` of the first such $`p`, or of the temporary.
:::

:::readable MojoGrimoire.Check.receiverByCopy MojoGrimoire.Check.copiedReceiver
*Rule: a copied receiver.* A receiver passed `var` to a `self` that the
origin names, and not transferred with $`\hat{}`, is a copy. Reading the
result would read this temporary after its destruction.
:::

:::readable MojoGrimoire.Check.consumedTemp MojoGrimoire.Check.bindOrigins
A reference bound to such a result keeps an uninitialized origin for
the temporary. Even if the origin names another argument too, a read
through the binding needs them all initialized. In
`ref r = f(xs.copy())`, assigning a new value to `xs` leaves the copy
dead. Binding `ref s = r` carries the same origin to `s` without a read.
The binding records the shapes of what the reference points to
(`refShapes`), the temporary's among them.
:::

:::readable MojoGrimoire.Check.deadCall MojoGrimoire.Check.callCore
*Definition: the error of a call's value.* A call of a function, or of a
method on a place, whose origin names a `var` parameter gives the error of
a use of its reference, under any releases around it; a name that a
variable in scope hides calls no function. Any other expression gives
none.
:::

:::readable MojoGrimoire.Check.Signature.ownedOrigin_none MojoGrimoire.Check.Signature.liveRef_parts
A signature without an origin names no `var` parameter. A live result
reference has an origin, and that origin names no `var` parameter.
:::

:::readable MojoGrimoire.Check.deadValue MojoGrimoire.Check.deadCall_of_core
A read of the value of a call that identifies a consumed argument
is rejected. An expression with no call at its head, after removing
any releases, identifies no consumed argument this way.
:::

:::readable MojoGrimoire.Check.passOn MojoGrimoire.Core.Param.passOn
*Definition: mutability through a parameter.* A reference that a callee
returns through a `mut` or `var` parameter may be changed; through a `ref`
parameter, when its argument may be; through a `read` parameter, never.
A reference to a part that a name of a pattern may not change is an immutable
one, whatever the argument is.
:::

```pins
MojoGrimoire.Check.receiverByCopy 13707396083365222328

MojoGrimoire.Check.consumedTemp 5425244776382253924

MojoGrimoire.Check.bindOrigins 11037604077250517808

MojoGrimoire.Check.deadCall_of_core 7156438942945082738

MojoGrimoire.Check.deadValue 472672731158735009

MojoGrimoire.Check.Signature.liveRef_parts 2315213379628565475

MojoGrimoire.Check.Signature.ownedOrigin_none 1563442148761376880

MojoGrimoire.Check.callCore 6574801341720775734

MojoGrimoire.Check.deadCall 16020807631172702596

MojoGrimoire.Check.copiedReceiver 12316303786186664898

MojoGrimoire.Check.deadUse 16135124691601747031

MojoGrimoire.Check.ownedTemp 10724719759649281734

MojoGrimoire.Check.ownedArgs 14976899705537223071

MojoGrimoire.Check.Signature.liveRef 7112218624945838055

MojoGrimoire.Check.Signature.ownedOrigin 2173099425480872869

MojoGrimoire.Check.passOn 9943099988669365418

MojoGrimoire.Core.Param.passOn 220915526375173191
```
