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

:::readable MojoGrimoire.Parse.keptDefault MojoGrimoire.Parse.defaultOutside
*Rule: the default values the subset keeps.* A default value is an
integer literal, maybe negated, of a parameter of a number type, or `True` or
`False` of a `Bool` one, or `None` of an optional value. Any other, such as a call, which Mojo evaluates
once when it compiles the program, or a string literal, is outside the
subset, as is a default value in a trait's method, whose value a call
through a type parameter would take in place of the struct's.
:::

```pins
MojoGrimoire.Parse.defaultDecl 10781606846552475599

MojoGrimoire.Parse.defaultArgs 12958990041740915349

MojoGrimoire.Parse.keptDefault 1627248933246555271

MojoGrimoire.Parse.defaultOutside 7308495261699015371

MojoGrimoire.Parse.defaultValues 12877456039381784769
```
