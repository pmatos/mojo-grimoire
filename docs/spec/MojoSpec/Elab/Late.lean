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
among the getter's arguments, those that a reference returned by a call
among them points into, those of the subscripts read late among
them and those that a literal among them reads, at any depth, live until
then, and so does what the later operands use while its
arguments are evaluated. The indices of such a place are read when it is
evaluated, before the getter is called. The getter
destroys what it last uses right after it is called; when it returns a
reference, what the reference points into lives until the operation is
done, as for any call that returns one.
:::

:::readable MojoGrimoire.Elab.boundOperand MojoGrimoire.Elab.refGetter MojoGrimoire.Elab.literalOrder
*Definition: the elements of a literal in read order.* A list literal reads
its elements in their order, except the subscripts read late whose getter
returns a reference. It reads what these references point into after the
other elements. If `q[0]` returns a reference into `q`, then
`[q[0], a.n]` destroys `a` before `q`.
:::

:::readable MojoGrimoire.Elab.readStep MojoGrimoire.Elab.inLoadOrder
*Definition: the operands of a call in read order.* A call reads the sources
of its copies and its literals first, then its plain places, each in operand
order (`MojoGrimoire.Check.LoadOrder`). What a getter's reference points into
counts as a plain place, or as a copy if it fills a `var` parameter.
:::

```pins
MojoGrimoire.Elab.placeSlots 8865194776918247838

MojoGrimoire.Elab.isGetter 4040889971812839083

MojoGrimoire.Elab.lateValue 13873976254594349907

MojoGrimoire.Elab.boundOperand 16319946180627298869

MojoGrimoire.Elab.refGetter 7505743044698456220

MojoGrimoire.Elab.literalOrder 14208263041373942101

MojoGrimoire.Elab.readStep 2548225960360954693

MojoGrimoire.Elab.inLoadOrder 4884237121371073446
```
