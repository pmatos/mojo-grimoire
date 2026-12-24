import VersoManual
import MojoGrimoire.Core.Getters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Methods that read and write a part of a value: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.attributeCall MojoGrimoire.Core.attributeIndex MojoGrimoire.Core.attribute? MojoGrimoire.Core.indexValue MojoGrimoire.Core.indexValues
*Definition: an attribute that a method answers.* When the struct of $`p` has
no member $`x`, the attribute $`p.x` is a place like a subscript of $`p`,
whose index is the name $`x`. As an argument, that index is a string literal. The several
indices of $`p[i, j]` are each an argument.
:::

:::readable MojoGrimoire.Core.getterOf MojoGrimoire.Core.setterOf MojoGrimoire.Core.setterFor MojoGrimoire.Core.getterFor
*Definition: getters and setters.* A subscript is read by `__getitem__` and
written by `__setitem__`. An attribute that a method answers is read by
`__getattr__` and written by `__setattr__`. The two of a pair name each other.
:::

:::readable MojoGrimoire.Core.pairedCallee MojoGrimoire.Core.setterCallee
*Definition: a call of a setter.* The call that `q[i] = e` or `q.x = e` makes
names the setter of the struct of $`q` as its callee. A call of the setter
that a program writes stays a method call.
:::

```pins
MojoGrimoire.Core.attributeCall 11030243711037797659

MojoGrimoire.Core.attributeIndex 9650092526015690313

MojoGrimoire.Core.attribute? 14591007002565678755

MojoGrimoire.Core.indexValue 11227341841761199342

MojoGrimoire.Core.indexValues 3903987350557703672

MojoGrimoire.Core.getterOf 10838158702317916758

MojoGrimoire.Core.setterOf 18032382905924541433

MojoGrimoire.Core.setterFor 16036633324650338088

MojoGrimoire.Core.getterFor 8414678088020586913

MojoGrimoire.Core.pairedCallee 3028105216015538872

MojoGrimoire.Core.setterCallee 2574355859835628086
```
