import VersoManual
import MojoGrimoire.Check.Registers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.Registers` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Values in registers: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.inRegister
*Definition: what is passed by register.* A view and a `StaticString` are passed by register, as a value of
type $`\mathsf{Int}` is.
:::

:::readable MojoGrimoire.Check.returnedInRegisters MojoGrimoire.Check.ownMismatch
*Rule: a declaration that may raise.* One that returns its result in registers counts one mismatch of its own
when it may raise, whether or not the caller may. So with `def f(n: Int) -> Int` and
`def f(k: Int) raises -> Int` the call `f(4)` runs the first. A result is returned in registers when it is
passed by register, when it is `None`, a function or a struct that is `RegisterPassable`, and when it is an optional value or
a tuple of such values. A `String`, a list, an array, a dictionary and any other struct is returned in memory
whether or not the declaration may raise, so with these results the same two declarations tie and the call is ambiguous. An
initializer gives a struct and counts as one of these. A result that is a reference is an address, and is returned in registers.
:::

:::readable MojoGrimoire.Check.holdsRegister
*Definition: what an optional value holds.* An `Optional[T]` holds a value passed by register when a `T` is passed so.
:::

```pins
MojoGrimoire.Check.inRegister 16642400130105516167

MojoGrimoire.Check.returnedInRegisters 9233153479778807167

MojoGrimoire.Check.ownMismatch 6552336189796723252

MojoGrimoire.Check.holdsRegister 9674254727845975027
```
