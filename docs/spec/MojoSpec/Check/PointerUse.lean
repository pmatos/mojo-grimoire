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
that it is bound to.
:::

:::readable MojoGrimoire.Check.textSteps MojoGrimoire.Check.neededShapes
*Rule: pointers into a text.* A view of a text has the origin of the text, and so does a pointer
to one of its bytes. Any change of the text, an assignment included, ends the use of such a
pointer, as a change of a list ends that of a pointer to an element.
:::

:::readable MojoGrimoire.Check.pointeesOf MojoGrimoire.Check.pointees
*Rule: the target as a place.* `p[]` can be read, assigned, borrowed and passed
on like a reference with the origins of `p`. It can be changed when `p` can
change its target.
:::

:::readable MojoGrimoire.Check.sharedPointer MojoGrimoire.Check.checkSharedAccess
*Rule: pointers in one literal.* A literal of two or more pointers that can
change their targets is `argumentExclusivity`, because each could change what
another points to. Pointers that only read may share a literal.
:::

:::readable MojoGrimoire.Check.givenPointer
*Rule: a type before a pointer.* `Pointer[T, o](p)` needs a pointer to a value
of type $`T` whose places are all within `o`. A pointer that only reads does
not become one that can change its target. Otherwise no initializer takes it,
`noMatchingInit`. A cast of the origin must keep whether the pointer can change
its target, `typeMismatch` otherwise.
:::

:::readable MojoGrimoire.Check.readPassed MojoGrimoire.Check.readTarget
*Rule: a pointer passed to a call.* A call may reach the target of a pointer
that it is passed, so the target must have a value. The methods of the pointer
itself read only the pointer, and `p[]` reads the target when its value is
used.
:::

```pins
MojoGrimoire.Check.Access.canChange 10407184019809383042

MojoGrimoire.Check.scopeOrigins 9100170662449268243

MojoGrimoire.Check.scopeOrigins.byCaller 1951474122755903685

MojoGrimoire.Check.settledSig 14989339396212750340

MojoGrimoire.Check.settledResult 6112678022377261870

MojoGrimoire.Check.pointeesOf 17394410987643976395

MojoGrimoire.Check.pointees 14385332462896665297

MojoGrimoire.Check.sharedPointer 3208293285951332244

MojoGrimoire.Check.checkSharedAccess 2017441811672216775

MojoGrimoire.Check.givenPointer 6485171124038856996

MojoGrimoire.Check.readPassed 12415448703758048846

MojoGrimoire.Check.readTarget 4558099781249077134

MojoGrimoire.Check.textSteps 14763846538677389068

MojoGrimoire.Check.neededShapes 15936821737229065577
```
