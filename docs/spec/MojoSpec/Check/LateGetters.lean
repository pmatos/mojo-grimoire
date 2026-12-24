import VersoManual
import MojoGrimoire.Check.LateGetters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.LateGetters`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Subscripts and attributes read late: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.lateGetter MojoGrimoire.Check.pairedMethod
*Definition: subscripts read late.* A call of $`S.\mathtt{\_\_getitem\_\_}`
that inference makes of a subscript $`p[i]` is read late when $`S` also
declares `__setitem__`, and so is a call of `__getattr__` when $`S` declares
`__setattr__`: the subscript is then a place of its own, which
Mojo reads, as it reads a place operand, once every operand of its
operation is evaluated, when it calls the getter. With no setter the
subscript is a value, and the getter is called in order. Of several setters,
the one that goes with a getter takes the same indices, if there is such a one.
:::

```pins
MojoGrimoire.Check.lateGetter 1008353320042045273

MojoGrimoire.Check.pairedMethod 18188183307376344701
```
