import VersoManual
import MojoGrimoire.Check.LibraryNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.LibraryNames` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Names of the library's parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.required MojoGrimoire.Check.unnamed MojoGrimoire.Check.optional
*Definition: kinds of parameters.* A parameter of the library takes an argument by
position or by its name, or by position alone, and some may be left out.
:::

:::readable MojoGrimoire.Check.libraryFunction MojoGrimoire.Check.listParameters MojoGrimoire.Check.arrayParameters MojoGrimoire.Check.viewParameters MojoGrimoire.Check.textParameters MojoGrimoire.Check.libraryMethod
*Table: the names.* `len`, `Int`, `Bool` and `Error` take `value`; `range` takes
`end`, `start` and `end`, or `start`, `end` and `step`; `min` and `max` take no
keyword; `chr` takes `c`, `ord` `s`, `ascii` `value`, `atol` `str_slice` and `base`,
and `atof` `str_slice`. The methods of a list, an array, a view and a String have the names that the
definitions list. The library states a list's `append` and `insert` with
names, yet they take none by keyword.
:::

:::readable MojoGrimoire.Check.libraryGetter
*Table: indices.* The one index of a list, an array, a view, a number or a
`range` is named `idx`, and a String has a getter that takes `byte`. A slice
is given by position only.
:::

:::readable MojoGrimoire.Check.lacksMember
*Rule: a missing method.* A call of a method that the type does not have is an
unknown attribute, whatever its arguments.
:::

:::readable MojoGrimoire.Check.uninitLength
*Limit: elements with no value.* `resize(unsafe_uninit_length=n)` on a list is not
covered.
:::

```pins

MojoGrimoire.Check.required 6046433237571243294

MojoGrimoire.Check.unnamed 7989406745210586365

MojoGrimoire.Check.optional 14672164875551407909

MojoGrimoire.Check.libraryFunction 13991726677290771786

MojoGrimoire.Check.listParameters 5526807179590715567

MojoGrimoire.Check.arrayParameters 5937897070532885701

MojoGrimoire.Check.textParameters 16342190179814850278

MojoGrimoire.Check.libraryMethod 5197312397470947866

MojoGrimoire.Check.lacksMember 2898916489738965010

MojoGrimoire.Check.uninitLength 14685635168910470201

MojoGrimoire.Check.libraryGetter 15700500735432541231

MojoGrimoire.Check.viewParameters 9850357119134981434
```
