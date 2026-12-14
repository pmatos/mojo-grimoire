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
(`targetShapes`), the temporary's among them.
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

```pins
MojoGrimoire.Check.receiverByCopy 17396927207367682626

MojoGrimoire.Check.consumedTemp 18335443534636029288

MojoGrimoire.Check.bindOrigins 7553732517718448602

MojoGrimoire.Check.deadCall_of_core 7156438942945082738

MojoGrimoire.Check.deadValue 5353385535747154928

MojoGrimoire.Check.Signature.liveRef_parts 2315213379628565475

MojoGrimoire.Check.Signature.ownedOrigin_none 1563442148761376880

MojoGrimoire.Check.callCore 6648710771427174517

MojoGrimoire.Check.deadCall 10496687724179701936

MojoGrimoire.Check.copiedReceiver 7405160971401239626

MojoGrimoire.Check.deadUse 6215307648100031029

MojoGrimoire.Check.ownedTemp 11134522294195357257

MojoGrimoire.Check.ownedArgs 322369968999606070

MojoGrimoire.Check.Signature.liveRef 18097143750362831397

MojoGrimoire.Check.Signature.ownedOrigin 17055626177372101744
```
