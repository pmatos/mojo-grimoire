import VersoManual
import MojoGrimoire.Parse.KeptTargets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the places of a pattern keep" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.keptTargets MojoGrimoire.Parse.keptTarget MojoGrimoire.Parse.keptName MojoGrimoire.Parse.hasIndex
*Rule: finding the places of a pattern.* In `a, b = e`, a variable and a field of
one keep nothing. A place inside an element of a list or an array, or in the
result of a call, is found before `e` and kept as a reference to it. So in
`xs[f()], b = e` the call of `f` comes first, and the element is the one that
the index named then.
:::

:::readable MojoGrimoire.Parse.keptPart MojoGrimoire.Parse.keptIndex MojoGrimoire.Parse.keptIndices MojoGrimoire.Parse.foundPlace
*Rule: the index that a setter takes.* When a struct has a setter, `s[f()]`
and `s[f()].n` keep the value of the call `f()`, and `s[i]` keeps nothing, as an
attribute `s.x` that a method writes does: the index is read when the element is stored. So `i, s[i] = 3, x` stores `x`
at 3. An index that names an element, as in `s[xs[0]]`, keeps a reference to it,
and one that is itself a part of such a subscript keeps what its own indices
compute. Of several indices, each is kept in this way.
:::

:::readable MojoGrimoire.Parse.storedLate
*Rule: a loop that assigns through a setter.* In `for s[f()].n in xs`, where the
struct of `s` has a setter, no reference can stand for the place. Each round runs the
calls in the indices where it would find another place, and gets, changes and stores
the element when it assigns the value. So with a range, `f` is called once more than
there are values, but the getter is not.
:::

:::readable MojoGrimoire.Parse.fieldOfCall? MojoGrimoire.Parse.TyEnv.findsNone
*Definition: a target that finds no place.* `1`, `a + 1`, a call that returns a
value, and a field of what such a call returns are values of their own. Nothing
can be stored into them, and nothing of them is kept.
:::

```pins
MojoGrimoire.Parse.keptTargets 10040974918292933859

MojoGrimoire.Parse.keptTarget 14189199457029757701

MojoGrimoire.Parse.keptName 14042153879580933560

MojoGrimoire.Parse.hasIndex 9133221831341157629

MojoGrimoire.Parse.keptPart 15792084810491063139

MojoGrimoire.Parse.keptIndex 7594066093478248310

MojoGrimoire.Parse.foundPlace 9678355144308575235

MojoGrimoire.Parse.keptIndices 10701775829404564070

MojoGrimoire.Parse.storedLate 3145517534469916355

MojoGrimoire.Parse.fieldOfCall? 8886861124053969278

MojoGrimoire.Parse.TyEnv.findsNone 11072865938510221617
```
