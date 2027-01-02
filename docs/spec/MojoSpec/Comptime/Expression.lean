import VersoManual
import MojoGrimoire.Comptime.Expression
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expressions of compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.use
*Rule: using a constant in the running program.* A use of a constant makes a
fresh value of it where it stands. Only a value of a type that is copied
implicitly is made so. For any other type the use is
`notMaterializable`: the program writes `materialize[N]()`, or asks for what it needs at compile
time, `comptime (len(N))`. In compile-time code a constant is used without being
made. A variable of the running program has no value there. A constant that
holds a type gives the running program the value that the name of the type is, and so does
the handle `reflect[T]`: `var r = reflect[Int]` is `typeAsValue`. A variable of the
type of a literal is still a variable: `comptime k = a` is `dynamicError`.
A function that lacks its parameters is a value that nothing keeps (`openFunctionName`).
A number of lanes makes a value of the struct `SIMDLength`, and a `DType` one of
the struct `DType`.
:::

:::readable MojoGrimoire.Comptime.bracketChecks
*Rule: types in the brackets of a call.* A type there that holds values of a
struct, such as `Optional[S]`, `List[S]` or `Tuple[S, Int]`, needs what `S` holds,
before anything else of the call: an error in a field of `S` comes first. `S` alone
needs nothing.
:::

:::readable MojoGrimoire.Comptime.misfits MojoGrimoire.Comptime.checkGivenOrigins MojoGrimoire.Comptime.fitsOpened MojoGrimoire.Comptime.isWritten MojoGrimoire.Comptime.checkArgument MojoGrimoire.Comptime.callOpen
*Rule: calling a function with parameters.* A call runs the instance that its
parameters name. Of several functions with one name it runs the one that fits it
best (`chosenRival`), if it takes the arguments: with `f(x: P[3, _])`, a `P[4, 5]` does
not fit. An argument of the wrong type is reported before a parameter
that has no value, and before a claim that does not hold.

The errors of `f[k](x)` come in this order: a name in the brackets that nothing declares, and what must be computed
there, as `k + 1`; the errors that `x` has by itself; the number of arguments; and at last a value in the
brackets that does not fit its parameter, such as a variable, a text for an `Int`, or one value too many. So
`f[k](nada)` is `unknownVariable`, and `f[k](1)` with a variable `k` is `valueAsType`. Without brackets too, the error
of an argument by itself comes before what is wrong with the call: `f(1 + "a")` is the error of the operator. An argument
that lacks only the type that its parameter gives, `[]`, `{x=1}`, `None` or the name of a function or a method, has
no error by itself.

A pointer whose origin is not within the one that the brackets name is `typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.methodOpen
*Rule: methods with parameters.* A method may have parameters of its own, after
those of its struct: `p.m[3](x)`. It may have a condition after `where`, which is
looked at after the arguments. Among several methods of one name a call runs the
one that fits it best, the receiver being its first argument, which no `*xs` takes, and one whose
condition does not hold fits nothing. Two that fit equally well are `ambiguousCall`, even
if one condition says more than the other.
:::

:::readable MojoGrimoire.Comptime.refuseDefaults
*Rule: a `lambda` is not of the type of another function.* With `def f[F: def(Int) -> Int](v: Int, g: F = lambda a: a + 1)`,
the call `f[type_of(h)](4, h)` runs `h`, and `f[type_of(h)](4)` is `typeMismatch`.
:::

```pins
MojoGrimoire.Comptime.use 17370157483386227986

MojoGrimoire.Comptime.callOpen 4822649298888885566

MojoGrimoire.Comptime.methodOpen 1291650511942733381

MojoGrimoire.Comptime.bracketChecks 17300495593147591410

MojoGrimoire.Comptime.checkGivenOrigins 11705855355482763430

MojoGrimoire.Comptime.fitsOpened 14379298372671211419

MojoGrimoire.Comptime.misfits 5621092272719452439

MojoGrimoire.Comptime.checkArgument 12559064011431382100

MojoGrimoire.Comptime.isWritten 53582340196804963

MojoGrimoire.Comptime.refuseDefaults 1162654852684312446
```
