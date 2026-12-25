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

:::readable MojoGrimoire.Comptime.hidesDefault
*Definition: a default beside another result.* A struct may have a method for the
same calls as a default of its trait, but with another result. This
specification does not cover calls of such a method.
:::

:::readable MojoGrimoire.Comptime.mapTypes MojoGrimoire.Comptime.withStrings MojoGrimoire.Comptime.checkedState MojoGrimoire.Comptime.checkDeclared MojoGrimoire.Comptime.declaredTypeError MojoGrimoire.Comptime.expand
*Rule: programs with compile-time code.* A program is valid when every
declaration is valid for all values of its parameters, no computation at compile
time fails in reached code, and each claim and each `comptime assert` that is
reached holds. All errors of the first kind come before the others, and those of
types among them can come before a syntax error. Such a
program runs as the program does that expansion gives, which has no
compile-time code. A `StaticString` is a `String` there, except as a parameter of a
function with no default values and no other function of its name. A struct with an `@implicit` initializer that has parameters
in brackets is outside this semantics.
:::

:::readable MojoGrimoire.Comptime.declarationTypes MojoGrimoire.Comptime.writtenByFields MojoGrimoire.Comptime.lackingWhere
*Rule: the error of a use whose condition fails.* A method, an operator or a
subscript that a type lacks only because a condition does not hold is
`violatedConstraint`, or `unprovenConstraint` where the condition is not known.
So is printing a struct with parameters that is `Writable` and has a field that
is not. Where a function or a type asks for the trait, the error is that of any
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
a type, or is assigned to, the types and the default values of its parameters are
read before that use is rejected, so their errors come first.
:::

```pins
MojoGrimoire.Comptime.lateOrder 8986609175839799292

MojoGrimoire.Comptime.closureOf? 1192494013235661394

MojoGrimoire.Comptime.withMovable 15140752837116723855

MojoGrimoire.Comptime.closureError 14480683990864750456

MojoGrimoire.Comptime.withStrings 2785512689537897519

MojoGrimoire.Comptime.checkDeclared 16024770040780582768

MojoGrimoire.Comptime.declaredTypeError 2059200929591910536

MojoGrimoire.Comptime.expand 13442858085677828491

MojoGrimoire.Comptime.mapTypes 10970208769829465614

MojoGrimoire.Comptime.declarationTypes 8736445164655088168

MojoGrimoire.Comptime.writtenByFields 16398501932247684334

MojoGrimoire.Comptime.lackingWhere 16287916202285805945

MojoGrimoire.Comptime.hidesDefault 6051419641741936593

MojoGrimoire.Comptime.checkedState 1858728908931381595

MojoGrimoire.Comptime.signatureFirst 10400605434268109316
```
