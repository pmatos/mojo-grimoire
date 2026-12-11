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

:::readable MojoGrimoire.Check.genericIndex MojoGrimoire.Check.indexParams MojoGrimoire.Check.indexLocs
*Definition: a generic index.* The `unsafe_get` of an array takes its
index with a generic type, any `Indexer`. Its signature takes the index
`read`, but a value of a generic type is passed by reference, even an
$`\mathsf{Int}`. So, among the locations a call passes, the index is
located as an argument passed by `ref` is, and is passed immutably: it is
never taken as passed mutably, even when it may change.
:::

:::readable MojoGrimoire.Check.methodArgLocs
*Definition: the locations of a method's arguments.* The locations that
the arguments of a method call pass are those of its parameters, with a
generic index located and passed immutably, then the element that a
generic parameter takes by reference. With the array passed
mutably, an index that may be the same location as the array, or a part
of it, is aliased.
:::

:::readable MojoGrimoire.Check.methodArgLocs_plain MojoGrimoire.Check.indexLocs_not_lent
*Theorem: plain methods and generic indices.* A method that takes no
generic index passes the locations its parameters pass, with a generic
element's. A generic index
is never passed mutably.
:::

```pins
MojoGrimoire.Check.genericIndex 14987534086568687428

MojoGrimoire.Check.indexParams 14057763200363777259

MojoGrimoire.Check.indexLocs 6903940934291380622

MojoGrimoire.Check.methodArgLocs 6159959534035193642

MojoGrimoire.Check.methodArgLocs_plain 828776113979445167

MojoGrimoire.Check.indexLocs_not_lent 8441057289564765097
```
