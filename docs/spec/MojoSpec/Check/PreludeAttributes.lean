import VersoManual
import MojoGrimoire.Check.PreludeAttributes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.PreludeAttributes` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "A name that nothing declares: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.unknownName
*Definition: the error of a name that is not in scope.* A name that nothing
in scope has is `unknownVariable`. The error is reported where and when the name is
looked up, so an earlier error comes first. `None` is a value with no attributes, so a
use of it as one is `unknownAttribute`. An overloaded function of the prelude, such as
`max`, is no value either, and a use of it as one is `ambiguousCall`.
:::

```pins
MojoGrimoire.Check.unknownName 4004561535946157275
```
