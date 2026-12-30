import VersoManual
import MojoGrimoire.Parse.FileConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.FileConstants` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The constants of files: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.openConstants
*Definition: ways to open a file.* These constants of `std.io.file` are the flags of `open` in C. `O_RDONLY`,
`O_WRONLY` and `O_RDWR` are integer literals, and the others are of the type `Int`.
:::

:::readable MojoGrimoire.Parse.kindConstants
*Definition: kinds of files.* These constants of `std.stat` are integer literals. `S_IFMT` covers the bits of
`st_mode` that give the kind, and each of the others is one kind: `S_ISREG(m)` holds when `m & S_IFMT == S_IFREG`.
:::

```pins
MojoGrimoire.Parse.openConstants 13939200270969588585

MojoGrimoire.Parse.kindConstants 10688420979175080893
```
