import VersoManual
import MojoGrimoire.Comptime.Declaration
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The constants of a declaration: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.checkMemberBounds MojoGrimoire.Comptime.declaredConstants
*Rule: constants of a declaration.* The type of every constant is checked,
used or not, and that of one with parameters of its own for unknown values of
them. Where several traits stand after the `:`, as in `comptime E: K & L`, each
of them must be one.
:::

```pins
MojoGrimoire.Comptime.checkMemberBounds 13330299318108687191

MojoGrimoire.Comptime.declaredConstants 801540134315028287
```
