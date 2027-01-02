import VersoManual
import MojoGrimoire.Comptime.Meanings
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Meaning MojoGrimoire.Comptime.Meaning.isVariable
*Definition: meanings.* A name of compile-time code stands for a value with
its type, a type, a combination of traits, a constant that is computed when it
is first used, a declaration that still needs arguments in brackets, such
as `Box` or `P[3, _]`, with the values that its parameters have so far, or
`reflect[T]` and what it can be asked. A parameter `*Ts` stands for several types,
and `*a: *Ts` for as many arguments. Every other name in a function is a variable of the running program,
which is $`\mathsf{dynamic}`. In a function inside another, a variable that it
captures is $`\mathsf{held}` by the closure or its caller, and any other
variable around it is $`\mathsf{uncaptured}`.
:::

:::readable MojoGrimoire.Comptime.Scope MojoGrimoire.Comptime.Scope.real MojoGrimoire.Comptime.Scope.dynamics MojoGrimoire.Comptime.Scope.after MojoGrimoire.Comptime.Scope.declares
*Definition: scopes.* The meaning of an expression depends on the names in
scope, the types and the declarations of the variables around it, the claims that are known to
hold there, and whether it is itself computed at compile time. If it is, it may
use no variable of the running program.
:::

```pins
MojoGrimoire.Comptime.Meaning 1568578513846632147

MojoGrimoire.Comptime.Meaning.isVariable 3092477614224611538

MojoGrimoire.Comptime.Scope 15761077836723253434

MojoGrimoire.Comptime.Scope.real 15255053875053893659

MojoGrimoire.Comptime.Scope.dynamics 8447391553360699254

MojoGrimoire.Comptime.Scope.after 9891685592252611618

MojoGrimoire.Comptime.Scope.declares 16887232815142234040
```
