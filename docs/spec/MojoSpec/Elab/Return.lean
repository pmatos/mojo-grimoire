import VersoManual
import MojoGrimoire.Elab.Return
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Return`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The values of a return: readable blocks" =>

:::moduleDocs (fingerprint := "2932044233165054681")
:::

The values that `print` and a `return` evaluate, and the helpers that a
return and an assignment share.

:::readable MojoGrimoire.Elab.elabPrintOps MojoGrimoire.Elab.elabPrintArgs (fingerprint := "9395866316684183240")
*Definition: the operands of print.* `print` reads its operands once every
operand is evaluated, and a place operand lives until it is done: each
operand is made explicit with the slots live after `print`, those of its
place operands and those that the later operands use live after it. The
places a literal operand reads are read when `print` reads it, so every
other operand keeps the places of the literals before and after it alive
until then, and the places the literal itself reads and no later read
uses die once it is built, before `print` writes. A
subscript that Mojo reads late calls its getter when `print` reads it, so
it is made explicit with only the slots live once `print` has read its
operands, and those of the subscripts read after it: what its getter last
uses dies right after the getter, before `print` writes, and every other
operand keeps the getter's places alive until then, as the places of the
getters before it, and what the later operands use, live as its arguments
are evaluated.
:::

:::readable MojoGrimoire.Elab.byRefOf MojoGrimoire.Elab.addPre MojoGrimoire.Elab.throughRef (fingerprint := "9575221339321751652")
*Definition: values built in place.* Mojo builds the value of a
call in the place it is assigned to. Through a reference bound with `ref`,
$`r = e`, when $`e` calls a function, a method or an initializer that
returns a value that is dropped, not a reference, the old value that $`r`
points to dies once the call's operands are read, before it runs, after
what else dies then: the call's operation gets $`r` last among the places
it destroys once its operands are read. When the call takes by
reference a slot that $`r` may point into, among the places of its
operands and the references they return (`byRefOf`), or returns a
reference, or $`e` is no call, the old value dies when the new value is
stored, as in execution's assignment.
:::

:::readable MojoGrimoire.Elab.refOperands (fingerprint := "155224387874630755")
*Definition: the operands that a call reads by reference.* A call's
operands are its arguments, and a method call's include its receiver; those
that its parameters do not take by value are read where they are, in order.
:::

:::readable MojoGrimoire.Elab.elabReturn (fingerprint := "16486337114125425465")
*Definition: the value of a return.* A call that returns a reference is
read once it is done, so the values it points into that the function owns
live until then, and die then, in the order of the owned slots. The call is
made one operand, so that they die after it is read, not before it is
made. A `return` of a place transfers the place through the kept slots; a
subscript read late keeps only what its getter's reference points into.
:::
