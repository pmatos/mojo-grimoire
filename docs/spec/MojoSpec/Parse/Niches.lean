import VersoManual
import MojoGrimoire.Parse.Niches
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.Niches` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Optional numbers of files: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.withNiches
*Rule: the number of no file.* The number -1 names no file, and an `Optional[RawFileDescriptor]` uses it for `None`.
So an optional value that is made of this number holds nothing. The rule holds wherever such a value is made.
:::

```pins
MojoGrimoire.Parse.withNiches 2599306973659374148
```
