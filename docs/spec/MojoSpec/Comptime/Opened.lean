import VersoManual
import MojoGrimoire.Comptime.Opened
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Open types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.splitText MojoGrimoire.Comptime.writtenType? MojoGrimoire.Comptime.constantNamed? MojoGrimoire.Comptime.renamedWords MojoGrimoire.Comptime.renamedTy
*Definition: reading a type by its text.* `P[3, _]` is the name `P` with one
list of arguments in brackets, and `Q[1][2]` the name `Q` with two. A name may be
that of a constant, which stands for the type that is its value.
:::

:::readable MojoGrimoire.Comptime.openLibrary MojoGrimoire.Comptime.libraryParams? MojoGrimoire.Comptime.libraryTy MojoGrimoire.Comptime.openApplied?
*Definition: generic types of the library.* `List`, `Optional`, `Set`, `Dict`,
`Array`, `SIMD` and `Scalar` have parameters as a struct of the program does, and
may leave them open: `Array[_, 2]`, `SIMD[_, 4]`. A struct or a constant of the
program that has such a name hides the type.
:::

:::readable MojoGrimoire.Comptime.opensIn MojoGrimoire.Comptime.openTy
*Rule: open types.* `P[3, _]` leaves the second parameter of `P` open, `P[...]`
and a bare `P` leave all of them open. `D[3]` leaves none open when the other
parameters have default values, which a bare `D` does not use. Inside another
type only brackets leave a parameter open: in `List[P[3, _]]` one is open, and
`List[P]` is no type.
:::

:::readable MojoGrimoire.Comptime.openedSig MojoGrimoire.Comptime.openedParams MojoGrimoire.Comptime.openedDecls MojoGrimoire.Comptime.takesOpen MojoGrimoire.Comptime.withOpened
*Rule: open types in a signature.* An argument of a function may have an open
type. Each parameter that the type leaves open is then a parameter of the
function, which only the argument gives: `def f(x: P[3, _])` means
`def f[b: Int, //](x: P[3, b])`, but for the name `b`, which the program reads as
`x.b`. No call gives such a parameter in brackets, and two arguments have
parameters of their own. So does an argument declared `Some[K]`, whose one type
parameter `K` bounds. The type of a parameter in brackets may be open in the same
way, `def f[v: P[3, _]]()`, and the value of that parameter tells what is open.
:::

```pins
MojoGrimoire.Comptime.splitText 16657628226416641751

MojoGrimoire.Comptime.writtenType? 13966419977740893723

MojoGrimoire.Comptime.constantNamed? 1127281589417245817

MojoGrimoire.Comptime.renamedWords 9584472629053889744

MojoGrimoire.Comptime.renamedTy 6493705099756607928

MojoGrimoire.Comptime.openLibrary 3334740098333542533

MojoGrimoire.Comptime.libraryParams? 4506914039786793230

MojoGrimoire.Comptime.libraryTy 365308964433133177

MojoGrimoire.Comptime.openApplied? 16476915897956898646

MojoGrimoire.Comptime.opensIn 13720374554061601926

MojoGrimoire.Comptime.openTy 17944722822156564046

MojoGrimoire.Comptime.openedSig 17331533011116694428

MojoGrimoire.Comptime.openedParams 16483689083353307411

MojoGrimoire.Comptime.openedDecls 9956368010921736144

MojoGrimoire.Comptime.takesOpen 9327436902599245500

MojoGrimoire.Comptime.withOpened 7480278175319639660
```
