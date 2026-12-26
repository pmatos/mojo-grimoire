import VersoManual
import MojoGrimoire.Check.PointerUse
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Pointers among the variables in scope" =>

:::moduleDocs
:::

The origin of a variable depends on how the function holds it, and the place
that a pointer gives is checked as a reference is.

:::readable MojoGrimoire.Check.Access.canChange MojoGrimoire.Check.scopeOrigins MojoGrimoire.Check.scopeOrigins.byCaller MojoGrimoire.Check.settledSig MojoGrimoire.Check.settledResult
*Definition: the variables in scope as origins.* A variable is its own place.
It can change unless it is a `read` parameter or a loop variable. A `ref`
parameter can change when the caller's place can. A reference has the places
that it is bound to. One to what a pointer with an untracked origin leads to has that origin.
:::

:::readable MojoGrimoire.Check.wholePairs
*Rule: parts of the variable of a loop over a dictionary.* The variable has the origin of the whole dictionary `d`.
So does the key or the value that `for k in d` and `for v in d.values()` give. In `for e in d.items()` a pointer to
`e.value` has the origin of a part `value` of `d`, and of no element of it. A pointer to `d[k]` has the origin of an
element.
:::

:::readable MojoGrimoire.Check.textSteps MojoGrimoire.Check.unlooped
*Rule: pointers into a text.* A variable that is a view of a text stands for the text. The type of
a pointer to one of its bytes, and that of a view that names its origin, lead to the bytes, a part of the
text. Any change of the text, an assignment included, ends the use of such a pointer, as a change of
a list ends that of a pointer to an element. The name of a loop over a list has the origin of the
list, not one of an element.
:::

:::readable MojoGrimoire.Check.pointeesOf MojoGrimoire.Check.pointees
*Rule: the target as a place.* `p[]` can be read, assigned, borrowed and passed
on like a reference with the origins of `p`. It can be changed when `p` can
change its target.
:::

:::readable MojoGrimoire.Check.openedPlaces
*Rule: the origin of a pointer argument in a result.* When the result is a
reference with an origin parameter, or with the origin `p.origin`, it points
into the places that the pointers in the argument point to. It can change them
when each of these pointers can and the origin does not say otherwise.
:::

:::readable MojoGrimoire.Check.openedSelf
*Rule: the origin of the receiver in a result.* A method of a struct with an
origin parameter can return `ref [Self.o] T`. The result points into the places
that the receiver's type names for $`o`, not into the receiver.
:::

:::readable MojoGrimoire.Check.sharedPointer MojoGrimoire.Check.checkSharedAccess
*Rule: pointers in one literal.* A literal of two or more pointers that can
change their targets is `argumentExclusivity`, because each could change what
another points to. Pointers that only read may share a literal. The same holds
for structs that hold pointers. Their types must also be the same, or the literal
is `typeMismatch`.
:::

:::readable MojoGrimoire.Check.givenPointer
*Rule: a type before a pointer.* `Pointer[T, o](p)` needs a pointer to a value
of type $`T` whose places are all within `o`. A pointer that only reads does
not become one that can change its target. Otherwise no initializer takes it,
`noMatchingInit`. A struct with origins before its arguments, `V[o](e)`, follows the
same rule for each origin.
A cast of the origin must keep whether the pointer can change
its target, `typeMismatch` otherwise.
:::

:::readable MojoGrimoire.Check.readPassed MojoGrimoire.Check.readTarget
*Rule: a pointer passed to a call.* A call may reach the target of a pointer
that it is passed, so the target must have a value. `p.copy()` and `p.as_imm()` are such calls. The other methods of
the pointer itself, such as `p.unsafe_offset(n)` and the comparisons, read only the pointer, and `p[]` reads the target when its value is
used. Reading one pointer of a struct that holds several uses the whole struct, so the
targets of the others must have values too.
:::

```pins
MojoGrimoire.Check.openedPlaces 6189221311917754958

MojoGrimoire.Check.Access.canChange 10407184019809383042

MojoGrimoire.Check.scopeOrigins 4452716241619685519

MojoGrimoire.Check.scopeOrigins.byCaller 1951474122755903685

MojoGrimoire.Check.settledSig 10527764018532400552

MojoGrimoire.Check.settledResult 4671325874932663759

MojoGrimoire.Check.pointeesOf 1221940985135905293

MojoGrimoire.Check.pointees 14385332462896665297

MojoGrimoire.Check.sharedPointer 11453575858021369502

MojoGrimoire.Check.checkSharedAccess 5892415147056615813

MojoGrimoire.Check.givenPointer 6485171124038856996

MojoGrimoire.Check.readPassed 2313391835245351418

MojoGrimoire.Check.readTarget 4558099781249077134

MojoGrimoire.Check.openedSelf 9971354718543624459

MojoGrimoire.Check.textSteps 12401333827203518685

MojoGrimoire.Check.unlooped 10256120364033990797

MojoGrimoire.Check.wholePairs 12794068377986580512
```
