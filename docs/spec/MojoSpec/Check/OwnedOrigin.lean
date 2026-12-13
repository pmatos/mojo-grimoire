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
`var`. The call consumes that argument, so the reference points to the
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
argument $`p\,\hat{}`, none for any other argument, a temporary. A call
that passes a temporary there is rejected wherever it appears, since no
use of its reference is valid. See Appendix A for the case of an
unused result. A read of the consumed value is `uninitializedUse`
of the first such $`p`, or of the temporary.
:::

:::readable MojoGrimoire.Check.copiedReceiver
*Rule: a copied receiver.* A receiver passed `var` to a `self` that the
origin names, and not transferred with $`\hat{}`, is a copy, a temporary:
the call is rejected as a use of it.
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

:::readable MojoGrimoire.Check.listInitElem_of_liveRef
*Lemma: a method that returns a reference.* A list's method whose
signature gives a reference that is still live is no initialization of a
list.
:::

```pins
MojoGrimoire.Check.deadCall_of_core 7156438942945082738

MojoGrimoire.Check.deadValue 5353385535747154928

MojoGrimoire.Check.Signature.liveRef_parts 2315213379628565475

MojoGrimoire.Check.Signature.ownedOrigin_none 1563442148761376880

MojoGrimoire.Check.callCore 12634664127127012849

MojoGrimoire.Check.deadCall 7712427203068591540

MojoGrimoire.Check.copiedReceiver 7405160971401239626

MojoGrimoire.Check.deadUse 6215307648100031029

MojoGrimoire.Check.ownedTemp 11134522294195357257

MojoGrimoire.Check.ownedArgs 9395313402830873428

MojoGrimoire.Check.Signature.liveRef 18097143750362831397

MojoGrimoire.Check.Signature.ownedOrigin 17055626177372101744

MojoGrimoire.Check.listInitElem_of_liveRef 15364628302108123391
```
