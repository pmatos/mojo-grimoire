import VersoManual
import MojoGrimoire.Check.FunValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.FunValue` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Functions as values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.funRefTy MojoGrimoire.Check.argumentAt MojoGrimoire.Check.unsettled MojoGrimoire.Check.rejectOpen MojoGrimoire.Check.valueAt MojoGrimoire.Check.funRefAt MojoGrimoire.Check.valueAt_of_ne MojoGrimoire.Check.takesOrigin MojoGrimoire.Check.isTypeParameter MojoGrimoire.Check.checkConstantFunction
*Definition: a function as a value.* The name of a function of the
program, written where a value is expected and hidden by no variable, is
a value of the function's type. Naming it instantiates the function, as a
call of it does. Where a value of a function type is expected, as by a
declaration, an assignment, a value argument, a returned value or an
element of a typed literal, the name has that type when its own converts
to it as a function's name does, and its own type otherwise; any other
value has its own type. A C function has no type of its own. It has the type
that its call gives it.

The name of several functions is a value only where the type expected chooses
one of them: `var g: def(Bool) thin -> Int = h` takes the `h` whose type
converts to that type. Where a type is expected and none is chosen, the name is
a `typeMismatch`, and where no type is expected, `ambiguousCall`. As an
argument it waits for the type of its parameter, so it has no error of its own
before the call is matched. The type of a parameter that is a type parameter
chooses none: `ambiguousCall`. The method of a value, named without a call, is such a name
that nothing can choose: where it is an argument it is a `typeMismatch`.

A generic function is a value once its type arguments are written, `f[Int]`. With
wrong ones it is the error that a call `f[…](…)` is. Its name alone is
`arityMismatch` where a variable, a list or a parameter would hold it.

A function with a `ref` parameter has a hidden parameter in brackets, the origin of the
argument, and a value of the running program would leave it open. So such a function is
`arityMismatch` where no type is expected, as in `var h = f`, and where a type parameter takes
it. Where another type is expected, it is a `typeMismatch`. A constant may be such a function
(`checkConstantFunction`): in `comptime h: def(ref s: S) thin -> Int = f` the type of `f` must
convert to the type that is written.
:::

```pins
MojoGrimoire.Check.funRefTy 6311211613111353350

MojoGrimoire.Check.valueAt 494526229598070298

MojoGrimoire.Check.funRefAt 13889442500097363546

MojoGrimoire.Check.valueAt_of_ne 258206986263261534

MojoGrimoire.Check.unsettled 10064035382013948912

MojoGrimoire.Check.argumentAt 11297974184098873451

MojoGrimoire.Check.rejectOpen 1232374661812686083

MojoGrimoire.Check.takesOrigin 12435025460927106592

MojoGrimoire.Check.isTypeParameter 13771763836814422626

MojoGrimoire.Check.checkConstantFunction 14104670260501597256
```
