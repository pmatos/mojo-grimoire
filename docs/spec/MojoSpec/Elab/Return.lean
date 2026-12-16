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

:::moduleDocs
:::

The values that `print` and a `return` evaluate, and the helpers that a
return and an assignment share.

:::readable MojoGrimoire.Elab.elabPrintOps MojoGrimoire.Elab.elabPrintArgs
*Definition: the operands of print.* `print` reads its operands once every
operand is evaluated, and a place operand lives until it is done: each
operand is made explicit with the slots live after `print`, those of its
place operands and those that the later operands use live after it. The
places a literal operand reads are read when `print` reads it, so every
other operand keeps the places of the literals before and after it alive
until then, but for the getter of a subscript read late after the
literal, which is called once the literal is built. The places the literal itself reads and no later read
uses die once it is built, before `print` writes; its elements are
evaluated in turn, with what the later operands use and the places of
the operands read late before it live, as the arguments of a subscript
read late are. A
subscript that Mojo reads late calls its getter when `print` reads it, so
it is made explicit with only the slots live once `print` has read its
operands, and those of the subscripts and the literals read after it: what its getter last
uses dies right after the getter, before `print` writes, but
what a reference that it returns points into lives until `print` has
written. Every other
operand keeps the getter's places alive until then, as the places of the
getters before it, and what the later operands use, live as its arguments
are evaluated.
:::

:::readable MojoGrimoire.Elab.refOperands
*Definition: the operands that a call reads by reference.* A call's
operands are its arguments, and a method call's include its receiver; those
that its parameters do not take by value are read where they are, in order.
:::

:::readable MojoGrimoire.Elab.elabReturn
*Definition: the value of a return.* A call that returns a reference is
read once it is done, so the values it points into that the function owns
live until then, and die then, in the order of the owned slots. The call is
made one operand, so that they die after it is read, not before it is
made. A `return` of a place transfers the place through the kept slots; a
subscript read late keeps only what its getter's reference points into. A
`return` of a field of a parameter that dies field by field, named
directly or through a reference, copies it, and the field dies once it is
read.
:::

```pins
MojoGrimoire.Elab.elabPrintOps 4925315395995956462

MojoGrimoire.Elab.elabPrintArgs 3940887599292272087

MojoGrimoire.Elab.refOperands 155224387874630755

MojoGrimoire.Elab.elabReturn 17335314006988122297
```
