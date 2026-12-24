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

:::readable MojoGrimoire.Check.funRefTy MojoGrimoire.Check.valueAt MojoGrimoire.Check.funRefAt MojoGrimoire.Check.valueAt_of_ne
*Definition: a function as a value.* The name of a function of the
program, written where a value is expected and hidden by no variable, is
a value of the function's type. Naming it instantiates the function, as a
call of it does. Where a value of a function type is expected, as by a
declaration, an assignment, a value argument, a returned value or an
element of a typed literal, the name has that type when its own converts
to it as a function's name does, and its own type otherwise; any other
value has its own type. A C function has no type of its own. It has the type
that its call gives it.
:::

```pins
MojoGrimoire.Check.funRefTy 9411484412922031197

MojoGrimoire.Check.valueAt 16010846027042022602

MojoGrimoire.Check.funRefAt 13889442500097363546

MojoGrimoire.Check.valueAt_of_ne 258206986263261534
```
