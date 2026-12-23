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

MojoGrimoire.Check.required 11439646139685403646

MojoGrimoire.Check.unnamed 6793423703558507973

MojoGrimoire.Check.optional 8689573844571786063

MojoGrimoire.Check.libraryFunction 1317427427913165116

MojoGrimoire.Check.listParameters 12485433524510754439

MojoGrimoire.Check.arrayParameters 15736635385713207402

MojoGrimoire.Check.textParameters 12079580856758277734

MojoGrimoire.Check.libraryMethod 9321221481507454474

MojoGrimoire.Check.lacksMember 78681095274495298

MojoGrimoire.Check.uninitLength 4538259610508385071

MojoGrimoire.Check.libraryGetter 15339130527853877174

MojoGrimoire.Check.viewParameters 4299155271987765066
```
