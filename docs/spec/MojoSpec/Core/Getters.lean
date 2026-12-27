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

:::readable MojoGrimoire.Core.indicesFor MojoGrimoire.Core.boundPair? MojoGrimoire.Core.indexTurns MojoGrimoire.Core.withoutTurns
*Definition: the methods of a place with several indices.* Such a place names the
getter and the setter that its indices choose, when these are not the first ones
declared. Indices that do not stand in the order of the getter's parameters are
evaluated in the order of the text, and then each belongs to its parameter.
:::

:::readable MojoGrimoire.Core.getterOf MojoGrimoire.Core.setterOf MojoGrimoire.Core.setterFor MojoGrimoire.Core.getterFor MojoGrimoire.Core.otherCopy
*Definition: getters and setters.* A subscript is read by `__getitem__` and
written by `__setitem__`. An attribute that a method answers is read by
`__getattr__` and written by `__setattr__`. The two of a pair name each other, and so do a getter
and a setter that take `*i`, for the same number of indices.
:::

:::readable MojoGrimoire.Core.laterName
*Definition: the name of a conversion that waits.* A conversion of an index that is made when its
getter runs is a method of this name, which a program cannot write.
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

MojoGrimoire.Core.indexValues 7447183509816121387

MojoGrimoire.Core.getterOf 5949366735810471844

MojoGrimoire.Core.setterOf 2242628446876043284

MojoGrimoire.Core.setterFor 381161726415741514

MojoGrimoire.Core.getterFor 16206062451645746410

MojoGrimoire.Core.pairedCallee 3028105216015538872

MojoGrimoire.Core.setterCallee 2574355859835628086

MojoGrimoire.Core.indicesFor 9799899186212193378

MojoGrimoire.Core.boundPair? 16075586968899650773

MojoGrimoire.Core.indexTurns 1341738820760068757

MojoGrimoire.Core.withoutTurns 16372322122134488629

MojoGrimoire.Core.otherCopy 16775891810222091024

MojoGrimoire.Core.laterName 12826734060454433139
```
