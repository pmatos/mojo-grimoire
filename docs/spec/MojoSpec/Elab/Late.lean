import VersoManual
import MojoGrimoire.Elab.Late
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Late`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Subscripts read late: readable blocks" =>

:::moduleDocs
:::

Subscripts that Mojo reads late: a subscript of a struct that
declares `__getitem__` and `__setitem__` calls its getter when its
operation reads the operand, once every operand is evaluated
(`MojoGrimoire.Check.lateGetter`). The places among the getter's arguments,
and those of the subscripts read late among them, live until then, and
until then also what the later operands use, since the arguments are
evaluated in operand order. The getter destroys what it last uses right
after it is called; one that returns a reference keeps alive only what
its reference points into, which the operation uses, as a call that
returns one does.

:::readable MojoGrimoire.Elab.placeSlots MojoGrimoire.Elab.isGetter MojoGrimoire.Elab.lateValue
*Definition: subscripts read late.* A subscript of a struct that declares
`__getitem__` and `__setitem__` is a call of its getter that Mojo makes
when its operation reads the operand (`lateGetter`). The places
among the getter's arguments, those of the subscripts read late among
them and those that a literal among them reads, at any depth, live until
then, and so does what the later operands use while its
arguments are evaluated. The indices of such a place are read when it is
evaluated, before the getter is called. The getter
destroys what it last uses right after it is called; when it returns a
reference, what the reference points into lives until the operation is
done, as for any call that returns one.
:::

```pins
MojoGrimoire.Elab.placeSlots 11597419753387572408

MojoGrimoire.Elab.isGetter 4040889971812839083

MojoGrimoire.Elab.lateValue 13873976254594349907
```
