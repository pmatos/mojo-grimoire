import VersoManual
import MojoGrimoire.Parse.LateFields
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When a field of a subscript is read" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.hasLateSubscripts MojoGrimoire.Parse.TyEnv.lateRead MojoGrimoire.Parse.TyEnv.lateField MojoGrimoire.Parse.TyEnv.latePart
*Definition: a part of a subscript.* When a struct has both `__getitem__` and
`__setitem__`, `s[i]` is read late, and so is a field `s[i].f`, a field of
that field, and a subscript `s[i][j]` or `s[i].f[j]` when what it is taken from
has both methods too. An attribute that `__getattr__` and `__setattr__` answer
is read late in the same way. A literal that has such an element is read late with it.
:::

:::readable MojoGrimoire.Parse.TyEnv.inert MojoGrimoire.Parse.TyEnv.settled
*Definition: an operand that does nothing.* A constant does nothing before
the operation that takes it. Nor does a place found without a call, which is read
when its value is converted, borrowed or copied. So a conversion of `x` sees
what a later argument assigned to `x`. A place whose getter is called with the
operation does nothing before it either.
:::

:::readable MojoGrimoire.Parse.TyEnv.gettersWait MojoGrimoire.Parse.TyEnv.indexFirst
*Rule: getters wait for the operands.* An operation evaluates all of its
operands before it calls the getter of the first. In `f(s[g()].n, h())` the
calls are `g`, `h` and then `s.__getitem__`, and in `s[i].m(h())`, where the
receiver is an operand too, `h` comes before the getter. An index is an operand
of what it is taken from: `s[i][g()]` calls `g` first. The getter of a struct
with no setter does not wait.
:::

:::readable MojoGrimoire.Parse.TyEnv.loadsWait MojoGrimoire.Parse.TyEnv.loadedFirst MojoGrimoire.Parse.TyEnv.operandParams MojoGrimoire.Parse.TyEnv.mixedLiteral MojoGrimoire.Parse.TyEnv.mixedElems
*Definition: what is read with the getters.* In the step that calls the
getters, an operation also copies the places given to `var` parameters and
makes its literals, each in its turn. In `f(x, s[i].n)`, where `f` takes `x` by
`var`, the copy of `x` comes before the getter. A literal `[x, s[i].n, y]` reads
`x`, calls the getter, reads `y`, and then reads the field. The same holds when
a pointer keeps what a getter gives.
:::

```pins

MojoGrimoire.Parse.hasLateSubscripts 13002694702968204090

MojoGrimoire.Parse.TyEnv.lateRead 14896469020084520835

MojoGrimoire.Parse.TyEnv.lateField 15796744201110966097

MojoGrimoire.Parse.TyEnv.latePart 13472037097780270624

MojoGrimoire.Parse.TyEnv.inert 2158518869120304717

MojoGrimoire.Parse.TyEnv.settled 2866859352034969446

MojoGrimoire.Parse.TyEnv.gettersWait 13257485607667837035

MojoGrimoire.Parse.TyEnv.indexFirst 1978558910262470873

MojoGrimoire.Parse.TyEnv.loadsWait 2229107228906741099

MojoGrimoire.Parse.TyEnv.loadedFirst 15270932424278734251

MojoGrimoire.Parse.TyEnv.operandParams 868251582876555509

MojoGrimoire.Parse.TyEnv.mixedLiteral 461476630226881862

MojoGrimoire.Parse.TyEnv.mixedElems 7756161746891416586
```
