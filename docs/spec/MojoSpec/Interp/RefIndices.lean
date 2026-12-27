import VersoManual
import MojoGrimoire.Interp.RefIndices
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable block of the section that renders
`MojoGrimoire.Interp.RefIndices` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Indices changed through their places: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.plainIndex MojoGrimoire.Interp.plainIndices MojoGrimoire.Interp.byRef MojoGrimoire.Interp.changedIndex MojoGrimoire.Interp.refIndices MojoGrimoire.Interp.byRefIndices MojoGrimoire.Interp.readIndices MojoGrimoire.Interp.readArgs
*Definition: an index changed through its place.* An index of a late
getter passed `mut`, which the setter takes `mut`, is passed by
reference when it is a plain place: a variable, a field of one, an
element of a list indexed by a literal or a variable, or what a getter
that returns a reference gives from such places (`plainIndex`). The
setter then changes that place itself. An index that is itself the value of a getter, and
stored by a setter, is stored back by that setter once the outer one has changed it: in
`bump(g[h[k]])` the setter of `g` runs, and then that of `h`. Any other index is a value built
for the call, and the setter changes only that copy.
:::

:::readable MojoGrimoire.Interp.setterArgs
*Definition: the arguments of the setter.* The setter that stores back what a call changed takes the index
that the getter read. A `var` parameter takes it for good: the index dies when the setter ends. A
value that is made anew for the setter is not kept anywhere else either.
:::

:::readable MojoGrimoire.Interp.indexedRef (pin := MojoGrimoire.Interp.Result.read)
*An indexed place.* A list or array index locates the element at
that position. The one lane of an `Int` shares its location, and that of a
number that only literals make is an `Int`. A range
subscript gives an integer value. In `r[i][0]`, the range is located
before evaluating `i` and read after it. The resulting integer is
fixed before its lane index is evaluated. A reference to that lane
requires a temporary. An index into `xs`, for a parameter `*xs`, gives the
location of that argument.
:::

```pins
MojoGrimoire.Interp.plainIndex 5231697466794295802

MojoGrimoire.Interp.plainIndices 16957694794781841711

MojoGrimoire.Interp.byRef 902222520146227621

MojoGrimoire.Interp.refIndices 3768825094020548999

MojoGrimoire.Interp.byRefIndices 2449144994136085699

MojoGrimoire.Interp.indexedRef 5313146960996821531

MojoGrimoire.Interp.Result.read 11173268804495183915

MojoGrimoire.Interp.changedIndex 2240165312785173819

MojoGrimoire.Interp.readIndices 12782152819519314630

MojoGrimoire.Interp.readArgs 8598925322671314997

MojoGrimoire.Interp.setterArgs 13173942569275913043
```
