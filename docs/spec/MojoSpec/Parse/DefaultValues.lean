import VersoManual
import MojoGrimoire.Parse.DefaultValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.DefaultValues` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Default values of parameters: readable blocks" =>

:::moduleDocs
:::

A call may leave out the arguments of the parameters that have default
values, from the first that has one.

:::readable MojoGrimoire.Parse.defaultDecl MojoGrimoire.Parse.defaultArgs MojoGrimoire.Parse.defaultValues
*Rule: a call that leaves arguments out.* A call of a function, of a
method, through a value or through its struct, or of a struct's
initializer, that gives its first inputs and leaves out the others takes
the default value of each one left out, converted to the type of its
parameter, when each of them has one. The
receiver of a method is its first input. When one of them has none, the
call's arity is as written, and too few arguments are `arityMismatch`. A
call through a type parameter takes only what the bounds declare, and a
trait declares no default value in the subset, so such a call may leave
out no argument.
:::

*Rule: default values are constants.* A default value may be any expression
that has a value at compile time. A call that leaves the argument out does what
the call does that names, for this parameter, a constant with this expression:
`f()` for `def f(a: S = S(3))` is `f(a=N)` with `comptime N: S = S(3)` beside
`f`. So the initializer of `S` runs once, when the program is compiled, and
what it prints is not seen, while each call makes and destroys a value of its
own. The constants among the arguments of the call and its default values are
made last, in the order of the parameters.

:::readable MojoGrimoire.Parse.literalDefault MojoGrimoire.Parse.defaultParams MojoGrimoire.Parse.computedDefault MojoGrimoire.Parse.computedDefaultLine
*Definition: default values to compute.* A literal of the type of its parameter
is its own value: a number, maybe negated, `True` or `False`, a string, or
`None` of an optional value or a `NoneType`. Any other default value is computed as the section
"Compile-time code" says, and so is one that a trait declares, which stands for
a value in each type that has the trait.
:::

```pins
MojoGrimoire.Parse.defaultDecl 10781606846552475599

MojoGrimoire.Parse.defaultArgs 12958990041740915349

MojoGrimoire.Parse.defaultValues 4640391757780147011

MojoGrimoire.Parse.literalDefault 6430870692394483930

MojoGrimoire.Parse.defaultParams 6638624564355732811

MojoGrimoire.Parse.computedDefault 4750129833055744602

MojoGrimoire.Parse.computedDefaultLine 18341915478877870667
```
