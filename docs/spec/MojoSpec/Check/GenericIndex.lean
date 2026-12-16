import VersoManual
import MojoGrimoire.Check.GenericIndex
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.GenericIndex` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Generic indices: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.genericIndex MojoGrimoire.Check.indexParams
*Definition: a generic index.* The `unsafe_get` of an array takes its
index with a generic type, any `Indexer`. Its signature takes the index
`read`, but a value of a generic type is passed by reference, even an
$`\mathsf{Int}`. So, among the locations a call passes, the index is
located as an argument passed by `ref` is, and is passed immutably.
:::

:::readable MojoGrimoire.Check.methodArgLocs
*Definition: the locations of a method's arguments.* The locations that
the arguments of a method call pass are those of its parameters, with a
generic index located and passed immutably, then the element that a
generic parameter takes by reference. The array is passed `ref`, which
is immutable too, so an index that is a location in the array is
accepted.
:::

:::readable MojoGrimoire.Check.methodArgLocs_plain
*Theorem: plain methods.* A method that takes no generic index passes
the locations its parameters pass, with a generic element's.
:::

```pins
MojoGrimoire.Check.genericIndex 12713425679671070632

MojoGrimoire.Check.indexParams 14057763200363777259

MojoGrimoire.Check.methodArgLocs 11840860748504600632

MojoGrimoire.Check.methodArgLocs_plain 828776113979445167
```
