import VersoManual
import MojoGrimoire.Comptime.Expand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Comptime.Expand`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The program without compile-time code: readable blocks" =>

:::moduleDocs
:::

A program with compile-time code stands for one without it.

:::readable MojoGrimoire.Comptime.keptIn
*Definition: a value that is never given away.* A variable whose type must be
destroyed by a call and that no call destroys is an error of the declaration that holds it.
:::

:::readable MojoGrimoire.Comptime.mapTypes MojoGrimoire.Comptime.withStrings MojoGrimoire.Comptime.checkedState MojoGrimoire.Comptime.withSettledText MojoGrimoire.Comptime.checkMade MojoGrimoire.Comptime.viewedProgram MojoGrimoire.Comptime.inferredWith MojoGrimoire.Comptime.settledStructs MojoGrimoire.Comptime.inferBeside MojoGrimoire.Comptime.viewedTypes MojoGrimoire.Comptime.checkDeclared MojoGrimoire.Comptime.declaredTypeError MojoGrimoire.Comptime.computedEffect MojoGrimoire.Comptime.expand
*Rule: programs with compile-time code.* A program is valid when every
declaration is valid for all values of its parameters, each part of it with the claims that
hold there (`claimedViews`; a type of the library that no claim is about is the
same everywhere), no computation at compile time fails in reached code, and each claim and each `comptime assert` that is
reached holds. All errors of the first kind come before the others, and those of
types among them can come before a syntax error. So a function with parameters that nothing calls may not destroy a
part out of the middle of a value either (`checkSplitParts`). Such a
program runs as the program does that expansion gives, which has no
compile-time code. A `StaticString` keeps its type there and in the check for all values,
also as a field, a result or an argument that is passed on. A function whose
`abi(e)` is computed has the convention that $`e` is, in both.
:::

:::readable MojoGrimoire.Comptime.indexError? MojoGrimoire.Comptime.holdsNumber
*Rule: a known index outside its array.* An index that is known before the program
runs and lies outside its array, or is negative, is an error of the function that it stands in, as
a `comptime assert` that fails is. With such an index in `main` and a failing
`comptime assert` in `f`, which `main` calls, the index is the error,
wherever the call stands. An index of a number is not one of these.
:::

:::readable MojoGrimoire.Comptime.declarationTypes MojoGrimoire.Comptime.writtenByFields MojoGrimoire.Comptime.lackingWhere
*Rule: the error of a use whose condition fails.* A method, an operator or a
subscript that a type lacks only because a condition does not hold is
`violatedConstraint`, or `unprovenConstraint` where the condition is not known.
A method that a trait with a condition would give counts among those of its name: a call that
fits none of them is `noMatchingMethod`.
So is printing a struct with parameters that is `Writable` and has a field that
is not. An initializer, one that copies or moves included, whose condition is
false is no initializer of the struct, and the call is `noMatchingInit`. Where a
function or a type asks for the trait, the error is that of any
type without it. The errors of the conditions in the head of a struct come after
those of all types, but for a field that cannot be copied.
:::

:::readable MojoGrimoire.Comptime.lateOrder
*Definition: the errors of paths.* A variable that is moved away through a reference
to it is found after all errors of types. A variable that has no value where it is
used, and a path without a `return`, are found last: first in the closures, the last
one made first, then in the functions and the methods, and then in the plain
functions inside others.
:::

:::readable MojoGrimoire.Comptime.closureOf? MojoGrimoire.Comptime.withMovable MojoGrimoire.Comptime.closureError
*Rule: a closure keeps its captures.* The body may not move a `var` capture away
for good: the closure would be left without it. It is `uninitializedUse` where the
body uses it after that, and else `uninitializedAtExit`. This specification does
not say what it means for a body to change a variable that it captures by `var`.
:::

:::readable MojoGrimoire.Comptime.signatureFirst
*Rule: the signature of a function used as no function.* Where the name of a function stands for
a type, also in brackets as in `List[f]`, or is assigned to, the types and the default values of its parameters are
read before that use is rejected, so their errors come first.
:::

```pins
MojoGrimoire.Comptime.computedEffect 8571236574198192213

MojoGrimoire.Comptime.lateOrder 8986609175839799292

MojoGrimoire.Comptime.closureOf? 1192494013235661394

MojoGrimoire.Comptime.withMovable 15140752837116723855

MojoGrimoire.Comptime.closureError 14480683990864750456

MojoGrimoire.Comptime.withStrings 14684461092689775492

MojoGrimoire.Comptime.checkDeclared 16732317152269345094

MojoGrimoire.Comptime.declaredTypeError 15022948264591488592

MojoGrimoire.Comptime.expand 16517728073145897074

MojoGrimoire.Comptime.mapTypes 10970208769829465614

MojoGrimoire.Comptime.declarationTypes 8736445164655088168

MojoGrimoire.Comptime.writtenByFields 16398501932247684334

MojoGrimoire.Comptime.lackingWhere 13032108856828738627

MojoGrimoire.Comptime.checkedState 18251098916139107063

MojoGrimoire.Comptime.signatureFirst 10841746882827466532

MojoGrimoire.Comptime.keptIn 2346567072734601565

MojoGrimoire.Comptime.checkMade 14875942942662417213

MojoGrimoire.Comptime.viewedProgram 18048904860390030668

MojoGrimoire.Comptime.viewedTypes 10575288231793628661

MojoGrimoire.Comptime.indexError? 17998497722283595024

MojoGrimoire.Comptime.holdsNumber 7691057244843601550

MojoGrimoire.Comptime.inferredWith 2323061222690088521

MojoGrimoire.Comptime.settledStructs 1909052288507237777

MojoGrimoire.Comptime.inferBeside 9086245994704994644

MojoGrimoire.Comptime.withSettledText 6728697373019680295
```
