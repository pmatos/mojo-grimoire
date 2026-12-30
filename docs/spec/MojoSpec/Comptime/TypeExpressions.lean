import VersoManual
import MojoGrimoire.Comptime.TypeExpressions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that an expression picks: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.typeExpression
*Rule: a conditional type.* `A if c else B` is the type `A` when `c` holds at
compile time, and else `B`. The names in `c` are looked up first, then
those in `A`, then those in `B`. Both must be types: `Int if True else 2` is
`valueAsType`. The condition is anything that converts to `Bool`, but whether a text
is empty is not known at compile time.

Where `c` depends on a parameter that is still open, the type is one of its own with
the traits that both `A` and `B` have. In `def f[b: Bool](x: Int if b else String)`
the body may copy and print `x`, and `f[True]` takes an `Int`.

`ref T` and `var y` are read as expressions, and in the place of a type they are
`invalidType`.
:::

:::readable MojoGrimoire.Comptime.rejectMarked MojoGrimoire.Comptime.rejectUnknown MojoGrimoire.Comptime.rejectValue MojoGrimoire.Comptime.elementTy
*Rule: a value in the place of a type.* A value is `valueAsType` where the type
of a variable, an argument, a result or a field is expected, and a `typeMismatch`
as an argument of another type: `x: 1 + 1` against `Optional[1 + 1]`. An error of
the expression itself comes before both, and so does a name in it that nothing declares:
`List[N + nosuch]` is `unknownVariable`. A constant and a trait are values there, so
`List[N]` is `typeMismatch` with `comptime N = 3` as with `comptime N = Copyable`. A value that only the running program has is
`valueAsType` in either place.

A type in brackets has all of its origins. `List[Pointer[Int, _]]` is a `typeMismatch` wherever it is written, and so are
`Optional[V]` and `Span[V, _]` for a struct `V` with an origin parameter, also when the value holds nothing.
:::

:::readable MojoGrimoire.Comptime.checkCount
*Rule: one argument too many.* A type of the library with more arguments than it takes, such as
`BitSet[2, DType.int32]`, is an `arityMismatch` whatever each argument is, but the names among them are resolved first:
`BitSet[Zork, 2]` is `unknownVariable`. The type of the numbers of an `IndexList` is given by name alone, so a
second argument by position is one too many there too.
:::

```pins
MojoGrimoire.Comptime.elementTy 8627094858790131360

MojoGrimoire.Comptime.checkCount 6830528207109488270

MojoGrimoire.Comptime.typeExpression 16758974127501552574

MojoGrimoire.Comptime.rejectMarked 10144932764341046669

MojoGrimoire.Comptime.rejectValue 7729594375321567598

MojoGrimoire.Comptime.rejectUnknown 17018400805480619815
```
