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

:::readable MojoGrimoire.Check.funRefTy MojoGrimoire.Check.methodReference MojoGrimoire.Check.referenceError? MojoGrimoire.Check.argumentAt MojoGrimoire.Check.unsettled MojoGrimoire.Check.valueAt MojoGrimoire.Check.funRefAt MojoGrimoire.Check.valueAt_of_ne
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
before the call is matched. The method of a value, named without a call, is such a name
that nothing can choose: where it is an argument it is a `typeMismatch`, and elsewhere
an `unsupportedBoundMethod`, or an `ambiguousCall` if several methods have that name.
:::

```pins
MojoGrimoire.Check.funRefTy 14128297758167379046

MojoGrimoire.Check.valueAt 5945795376220101657

MojoGrimoire.Check.funRefAt 13889442500097363546

MojoGrimoire.Check.valueAt_of_ne 258206986263261534

MojoGrimoire.Check.unsettled 10064035382013948912

MojoGrimoire.Check.methodReference 6660944543149728410

MojoGrimoire.Check.referenceError? 17796868000923197645

MojoGrimoire.Check.argumentAt 11297974184098873451
```
