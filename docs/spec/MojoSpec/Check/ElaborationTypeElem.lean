import VersoManual
import MojoGrimoire.Check.ElaborationTypeElem
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Places through an element of an Int" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TypeCleanup.indexed_reads MojoGrimoire.Check.TypeCleanup.try_fails
Whether a place goes through an element of an `Int` is found without changing anything. A failing action under a handler runs the handler from the state before the action.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Excused MojoGrimoire.Check.TypeCleanup.elem_excused MojoGrimoire.Check.TypeCleanup.binarySelf_excused
Consider a preliminary check of a place through an `Int` element
with every phase enabled. If the enclosing check does not require
every phase, a later error leaves the state unchanged. This also
holds for `noMatchingInit` of `Int` before instantiation. The rule
excludes an out-of-bounds constant index into an `Int`.

For such a deferred error in a compound assignment, the preliminary
and ordinary checks together have exactly the result of the ordinary
check alone. A type error in an index still comes first, even if the
function is never called.
:::

:::readable MojoGrimoire.Check.TypeCleanup.shape_extends MojoGrimoire.Check.TypeCleanup.indexed_shape MojoGrimoire.Check.TypeCleanup.elem_plain MojoGrimoire.Check.TypeCleanup.plain_same
The shape of a place depends only on the declared types of the visible bindings. A place that goes through no element of an `Int` is accepted and nothing changes. It still goes through none after any change that keeps the shape of the state.
:::

```pins
MojoGrimoire.Check.TypeCleanup.indexed_reads 1576022265126328277

MojoGrimoire.Check.TypeCleanup.try_fails 3953900005634585503

MojoGrimoire.Check.TypeCleanup.Excused 9912087829872878074

MojoGrimoire.Check.TypeCleanup.elem_excused 17089628886158324079

MojoGrimoire.Check.TypeCleanup.binarySelf_excused 11583717912707473335

MojoGrimoire.Check.TypeCleanup.shape_extends 523387308254352598

MojoGrimoire.Check.TypeCleanup.indexed_shape 11839451995784936306

MojoGrimoire.Check.TypeCleanup.elem_plain 9959339496178540490

MojoGrimoire.Check.TypeCleanup.plain_same 7531707933131538783
```
