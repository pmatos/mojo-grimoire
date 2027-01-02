import VersoManual
import MojoGrimoire.Comptime.Apply
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declarations with arguments in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.boundTo MojoGrimoire.Comptime.constantWith MojoGrimoire.Comptime.libraryWith MojoGrimoire.Comptime.functionValue MojoGrimoire.Comptime.applied
*Rule: declarations with arguments in brackets.* `P[3, 4]` is a type, `f[3]` a
function, and `Twice[3]`, for `comptime Twice[n: Int] = 2 * n`, a value.

Brackets bind the parameters that are still open, and `_` leaves one open. As long
as one is, the result is the declaration with fewer parameters:
`P[3, _][4]` is `P[3, 4]`. `...` leaves open all that nothing else binds. A
parameter that the brackets do not mention takes its default value, which
may depend on open ones, and without one it is `arityMismatch`. So are arguments
for a declaration with nothing open. Brackets after a trait or a type parameter are
`notAList`. The value of a constant may not need the
constant itself, whatever the arguments (`recursiveStruct`).
:::

:::readable MojoGrimoire.Comptime.appliedAs
*Rule: brackets after a function with a declared type.* They are for the parameters of the type, by its names, its order and its default values. A parameter that is
neither given nor left open by `_` or `...` takes its default value there, and without one it is `arityMismatch`. When none is left open, the result is a
function of a type without brackets. With `comptime f: def[a: Int, b: Int = 7](Int) thin -> Int = k`, `f[2]` is `k[2, 7]`, also where `k` has no default value or another one.
:::

:::readable MojoGrimoire.Comptime.reflected
*Rule: the handle of a type.* `reflect[T]` takes one type, of which its members tell
something. A value there is a `typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.openMember
*Rule: members of an open type.* A member of an open type is known when it needs
nothing that is open: with `comptime Q = P[3, _]`, `Q.a` is `3` and `Q.b` is
`arityMismatch`.
:::

:::readable MojoGrimoire.Comptime.firstOf MojoGrimoire.Comptime.candidates
*Definition: the declarations of a name.* A name in brackets, `f[3]`, that is no call
is the first function of the name that takes these brackets.
:::

:::readable MojoGrimoire.Comptime.askedMember
*Rule: members with parameters of a type parameter.* When a trait asks for
`comptime F[X: Copyable]: Movable`, `T.F[Int]` is a type of its own, of which the
bounds are known, and the same for the same arguments.
:::

:::readable MojoGrimoire.Comptime.appliesKnown
*Definition: library types with known arguments.* The type `SIMD[DType.int8, 4]`
has all its arguments, and so its members are known. A type with an argument that
is a parameter of the declaration around it has not.
:::

:::readable MojoGrimoire.Comptime.onlyPlain
*Rule: several functions for an open type.* A parameter that takes its type from the
argument takes, of several functions of one name, the one without parameters. If there
is none, or more than one, the call is `ambiguousCall`.
:::

:::readable MojoGrimoire.Comptime.valueInType MojoGrimoire.Comptime.unnamedType MojoGrimoire.Comptime.noMember MojoGrimoire.Comptime.rejectFunction
*Rule: a constant that is no type.* Where a type is expected, a constant that holds a value is
`valueAsType`, and so is a subscript of it, `K[0]`. If the value is a function whose signature names the constant, the
constant needs itself, `recursiveStruct`. A function made by brackets, `f[3]`, has no members. The name
of a function that is declared several times is `ambiguousCall` where no type is expected, and so is a constant
of that name. Where a number, a truth value or a text is expected, the name of any function is `typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.rejectLeftPack
*Rule: brackets that leave out `*Ts`.* A function or a method may stand with brackets and without a call. When
one of its parameters before `*Ts` has a default value and the brackets give nothing for `*Ts`, that is a `typeMismatch`:
with `def g[Q: AnyType = Int, *Ts: AnyType](…)`, `g[Int]` is an error, and `g[Int](x)` a call.
:::

```pins
MojoGrimoire.Comptime.boundTo 12014441116373052052

MojoGrimoire.Comptime.constantWith 4312194194974337174

MojoGrimoire.Comptime.libraryWith 16576372341824613887

MojoGrimoire.Comptime.functionValue 16542964625928093914

MojoGrimoire.Comptime.applied 8269331985347222914

MojoGrimoire.Comptime.firstOf 70696862025112287

MojoGrimoire.Comptime.candidates 5230888744865368244

MojoGrimoire.Comptime.reflected 6194141807528045720

MojoGrimoire.Comptime.openMember 8286667379475240550

MojoGrimoire.Comptime.askedMember 16382533777578838606

MojoGrimoire.Comptime.appliesKnown 825170669434358500

MojoGrimoire.Comptime.onlyPlain 17214937084402210150

MojoGrimoire.Comptime.valueInType 18376605768754975193

MojoGrimoire.Comptime.noMember 8781508317868036910

MojoGrimoire.Comptime.rejectFunction 8875684260810673661

MojoGrimoire.Comptime.unnamedType 1405945018403139135
MojoGrimoire.Comptime.appliedAs 13342209727995628873

MojoGrimoire.Comptime.rejectLeftPack 487036287718122655
```
