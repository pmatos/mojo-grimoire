import VersoManual
import MojoGrimoire.Comptime.Choice
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Which of several declarations a call runs: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Rival MojoGrimoire.Comptime.rivalName MojoGrimoire.Comptime.Rival.markers MojoGrimoire.Comptime.chooseRival
*Rule: overloads with parameters in brackets.* A declaration competes for a call
when its parameters in brackets all have a value there, from the brackets, from
the arguments or from its own default values, and its claims hold. It competes
with the types that these values give its other parameters, by the rule for all
overloads. Two things set it apart from a declaration without brackets:

- A parameter whose type is a parameter in brackets takes its argument in memory,
  whatever type the argument has. So `f(1)` prefers `def f(x: Int)` to
  `def f[T: Copyable](x: T)`. With the bound `TrivialRegisterPassable` it is as any
  other parameter.
- Among declarations that fit equally well, the one with the fewest parameters in
  brackets runs. Nothing else counts: neither a stricter bound nor a type such as
  `List[T]` in place of `T` makes a declaration a better fit, so a call that
  differs in these alone is `ambiguousCall`. A parameter that the type of an argument
  leaves open counts as one, so `f(x: P[3, 4])` goes before `f(x: P[3, _])`, that
  before `f(x: P)`, and `f(x: Set[_])` before `f(x: Set)`.

When none competes, it is `noMatchingInit` for a function and `noMatchingMethod`
for a method. An error in an argument is reported before either.
:::

:::readable MojoGrimoire.Comptime.telling MojoGrimoire.Comptime.misfitCall
*Rule: a member of the expected type tells nothing.* In `f(.a, x)` with `def f[T: Copyable](a: T, b: T)`
the value `x` tells what `T` is, and `.a` is a member of it. When every argument of the
type `T` is such a member, `T` has no value: `arityMismatch`, or `noMatchingInit` when `f` is
overloaded. When two declarations fit equally well, `ambiguousCall` comes before the lack of a type for `.a`.
:::

:::readable MojoGrimoire.Comptime.chosenRival
*Rule: calls in a body with parameters.* Such a body is read once, for all values
of its parameters, and its calls choose there. In `def h[T: Copyable](x: T)`,
`f(x)` runs a declaration that takes every `T`, also in `h[Int]`, though `f(1)`
outside it runs the one for `Int`.
:::

:::readable MojoGrimoire.Comptime.throughTrait
*Rule: defaults through a trait.* Where a struct has both a method of its own and the
default of a trait for the same calls (the section on default methods), the call `x.f()` on a
value whose type is a parameter `T: Tr` runs the default.
:::

:::readable MojoGrimoire.Comptime.Own MojoGrimoire.Comptime.ownSignatures MojoGrimoire.Comptime.Own.markerKey MojoGrimoire.Comptime.Own.unnamed MojoGrimoire.Comptime.Own.repeats
*Rule: redefinitions.* Two declarations of one name are the same one, `duplicate`,
when their parameters in brackets are of the same kinds with the same types or
bounds in the same order, their claims are equal, and their other parameters have
the same types once each parameter in brackets is known by its place. The names of
the parameters in brackets and their default values make no difference:
`f[n: Int](x: Int)` repeats `f[m: Int = 2](x: Int)`. Another bound, another number
or another claim makes an overload.
:::

```pins
MojoGrimoire.Comptime.Rival 16271140930199470592

MojoGrimoire.Comptime.rivalName 13676194847161846421

MojoGrimoire.Comptime.Rival.markers 10178499668900588218

MojoGrimoire.Comptime.chooseRival 9514580921917480999

MojoGrimoire.Comptime.chosenRival 12082555614867693606

MojoGrimoire.Comptime.Own 16539944587856765676

MojoGrimoire.Comptime.ownSignatures 4501607806284670426

MojoGrimoire.Comptime.Own.unnamed 8096578006951268727

MojoGrimoire.Comptime.Own.repeats 2027547497873689759

MojoGrimoire.Comptime.Own.markerKey 4253624153197689294

MojoGrimoire.Comptime.throughTrait 6494890465033371677

MojoGrimoire.Comptime.telling 1739637887160614711

MojoGrimoire.Comptime.misfitCall 16613935837424949163
```
