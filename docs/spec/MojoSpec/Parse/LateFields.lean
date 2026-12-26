import VersoManual
import MojoGrimoire.Parse.LateFields
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When a field of a subscript is read" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.lateRead MojoGrimoire.Parse.TyEnv.lateField MojoGrimoire.Parse.TyEnv.latePart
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

:::readable MojoGrimoire.Parse.TyEnv.storedBack MojoGrimoire.Parse.TyEnv.partOfLate MojoGrimoire.Parse.TyEnv.ofValue MojoGrimoire.Parse.TyEnv.copiedReference
*Definition: a part that is stored back.* When the getter of a subscript read
late gives a value, and not a reference, a change of a part of `s[i]` is a
change of a copy: of a field `s[i].f`, a field of that field, or a subscript
that is itself read late, `s[i][j]`. The setter then stores the copy, so `s`
has to be something that can change, and not the value that a call gives. A getter that
returns a reference which may not change, since `s` may not, gives a copy in the same way.
:::

:::readable MojoGrimoire.Parse.TyEnv.copiedOfValue?
*Definition: a part of a subscript of a value.* When a struct has a setter and a getter that
returns a reference, `make()[i].f = v` would change a copy of `make()[i]`, and there is no
variable whose setter could store it.
:::

:::readable MojoGrimoire.Parse.TyEnv.elementOfLate
*Rule: an element of a value that a getter gives.* When such a getter gives a list, an array
or a dictionary, nothing can assign to `s[i][j]`: the assignment is `immutablePlace`.
:::

:::readable MojoGrimoire.Parse.TyEnv.locatedLast MojoGrimoire.Parse.TyEnv.lateIndex
*Definition: a value made before its place is found.* An assignment to a part of
a subscript read late makes its value before the getter is called, whether the
getter gives a value or a reference. So does one to `s[t[i].n]`, where the
setter of `s` takes an index that a getter gives, unless the getter of `s` takes it as a `ref`.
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

:::readable MojoGrimoire.Parse.TyEnv.mixedTuple
*Definition: getters among the elements of a tuple.* A tuple literal takes its
elements as a list does: in `(s[i].n, x, s[j].n)` the first getter is called,
`x` is read, the second getter is called, and then the two fields are read.
:::

```pins
MojoGrimoire.Parse.TyEnv.elementOfLate 3362238978889215015

MojoGrimoire.Parse.TyEnv.lateRead 14896469020084520835

MojoGrimoire.Parse.TyEnv.lateField 15796744201110966097

MojoGrimoire.Parse.TyEnv.latePart 13472037097780270624

MojoGrimoire.Parse.TyEnv.inert 18145704660505675966

MojoGrimoire.Parse.TyEnv.settled 15552508609639835373

MojoGrimoire.Parse.TyEnv.gettersWait 13012657792412885100

MojoGrimoire.Parse.TyEnv.indexFirst 4235312035210127709

MojoGrimoire.Parse.TyEnv.loadsWait 2229107228906741099

MojoGrimoire.Parse.TyEnv.loadedFirst 12857192024323926493

MojoGrimoire.Parse.TyEnv.operandParams 868251582876555509

MojoGrimoire.Parse.TyEnv.mixedLiteral 461476630226881862

MojoGrimoire.Parse.TyEnv.mixedElems 1427915692410803666

MojoGrimoire.Parse.TyEnv.storedBack 17216295576654805844

MojoGrimoire.Parse.TyEnv.partOfLate 17707236337410462804

MojoGrimoire.Parse.TyEnv.ofValue 9147046678665658204

MojoGrimoire.Parse.TyEnv.locatedLast 8640047691487234543

MojoGrimoire.Parse.TyEnv.lateIndex 10846380443947335904

MojoGrimoire.Parse.TyEnv.mixedTuple 14937317922971119960

MojoGrimoire.Parse.TyEnv.copiedReference 12682558982923966969

MojoGrimoire.Parse.TyEnv.copiedOfValue? 8380853262534114909
```
