import VersoManual
import MojoGrimoire.Comptime.Misfits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Constants of another type" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.refuseMisfit MojoGrimoire.Comptime.expectedConstant? MojoGrimoire.Comptime.leavesFunction MojoGrimoire.Comptime.hereCall
*Rule: a constant where a struct is expected.* With `comptime K = [1, 2]`, `var x: E = K` is a
`typeMismatch` for a struct `E` of the program without an implicit conversion, and so is `raise K` in a
function that `raises E`, outside every `try`. Where the type is not wrong, the use of `K` is
`notMaterializable`.
:::

```pins

MojoGrimoire.Comptime.refuseMisfit 16881263157056077656

MojoGrimoire.Comptime.expectedConstant? 7593754028799938262

MojoGrimoire.Comptime.leavesFunction 1456459469276404798

MojoGrimoire.Comptime.hereCall 433144596319945145
```
