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
keyword. The methods of a list, an array, a view and a String have the names that the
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
MojoGrimoire.Check.required 11768511445898191640

MojoGrimoire.Check.unnamed 16173377821051181689

MojoGrimoire.Check.optional 1733006863981918022

MojoGrimoire.Check.libraryFunction 13332455624850094116

MojoGrimoire.Check.listParameters 1802386398911455293

MojoGrimoire.Check.arrayParameters 9545587920596269893

MojoGrimoire.Check.textParameters 4479860957954695541

MojoGrimoire.Check.libraryMethod 1851108164321969849

MojoGrimoire.Check.lacksMember 2898916489738965010

MojoGrimoire.Check.uninitLength 14685635168910470201

MojoGrimoire.Check.libraryGetter 2141363659488315323

MojoGrimoire.Check.viewParameters 2032114059515036294
```
