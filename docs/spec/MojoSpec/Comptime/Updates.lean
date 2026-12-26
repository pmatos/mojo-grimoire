import VersoManual
import MojoGrimoire.Comptime.Updates
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Augmented assignments with parameters in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.OpenPart.kind MojoGrimoire.Comptime.updateStep
*Rule: `q[i] op= e` where a getter or a setter has parameters in brackets.* When the
getter returns a reference, the operator changes what it refers to. When it gives
a value, a setter must stand beside it, and it is `immutablePlace` otherwise. The index is
evaluated first and once, then $`e`, then the getter gives the value, the operator changes
it, and the setter takes it. `q.x op= e` is the same with the name $`x` as a text. Where
`__getitem_param__` or `__getattr_param__` answers, it returns a reference, which is changed.
:::

:::readable MojoGrimoire.Comptime.readsAnyTime MojoGrimoire.Comptime.heldOperands
*Definition: operands that wait.* An operand that is a literal, a variable, a field of one,
or an operator on such operands is read where it is used. Any other one gets a hidden variable,
in the order of the text.
:::

```pins
MojoGrimoire.Comptime.OpenPart.kind 8975944412171933914

MojoGrimoire.Comptime.updateStep 5795958578976903030

MojoGrimoire.Comptime.readsAnyTime 11979866404275758704

MojoGrimoire.Comptime.heldOperands 2679874435037223426
```
