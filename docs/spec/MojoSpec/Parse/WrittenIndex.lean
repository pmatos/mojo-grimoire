import VersoManual
import MojoGrimoire.Parse.WrittenIndex
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.WrittenIndex`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Indices in annotations: readable blocks" =>

:::moduleDocs
:::

An annotation may hold an index.

:::readable MojoGrimoire.Parse.indexWithSelf MojoGrimoire.Parse.writtenIndex
*Definition: the index in an annotation.* An index that stands where a type
argument is expected is read as an expression from the text that the
annotation keeps. Within a struct, `Self` there designates that struct.
:::

```pins
MojoGrimoire.Parse.indexWithSelf 17945998974165624089

MojoGrimoire.Parse.writtenIndex 7442698545506470241
```
