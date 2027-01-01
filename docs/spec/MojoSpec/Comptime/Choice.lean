import VersoManual
import MojoGrimoire.Comptime.Choice
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Which of several declarations a call runs: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Rival MojoGrimoire.Comptime.rivalName MojoGrimoire.Comptime.functionBound? MojoGrimoire.Comptime.Rival.wider MojoGrimoire.Comptime.widerCost MojoGrimoire.Comptime.Rival.markers MojoGrimoire.Comptime.noRival MojoGrimoire.Comptime.chooseRival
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
- Where one declaration is bounded by a type of functions that may raise, `F: def() raises -> T`, and another by that
  of functions that do not, `F: def() -> T`, a function or a closure that does not raise converts to the
  first and fits the second as it is. So the second runs, however many parameters in brackets it has.
- A static method called through a value, `x.m(1)`, loses to a method that fits as well and takes the receiver.

When none competes, it is `noMatchingInit` for a function and `noMatchingMethod`
for a method. An error in an argument is reported before either.

The name of several functions tells the type of no parameter. Where a declaration has a parameter in brackets in the
type of the parameter that such a name is given for, and takes the arguments before it, the call is `ambiguousCall`,
whatever the other declarations take.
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
value whose type is a parameter `T: Tr` runs the default. A method of an extension that gives no trait is
found by such a call only when the struct has no other (`isWitness`). Where several methods of the struct fit the
requirement, each with a `where` of its own, the one whose condition holds runs.
:::

:::readable MojoGrimoire.Comptime.Own MojoGrimoire.Comptime.notingBrackets MojoGrimoire.Comptime.ownSignatures MojoGrimoire.Comptime.Own.markerKey MojoGrimoire.Comptime.checkedKey MojoGrimoire.Comptime.Own.unnamed MojoGrimoire.Comptime.Own.giver MojoGrimoire.Comptime.Own.repeats
*Rule: redefinitions.* Two declarations of one name are the same one, `duplicate`,
when their parameters in brackets are of the same kinds with the same types or
bounds in the same order, their claims are equal, and their other parameters have
the same types once each parameter in brackets is known by its place. The names of
the parameters in brackets and their default values make no difference:
`f[n: Int](x: Int)` repeats `f[m: Int = 2](x: Int)`. Another bound, another number
or another claim makes an overload. Methods of different extensions do not repeat each other.
:::

```pins
MojoGrimoire.Comptime.Rival 2847265299846435918

MojoGrimoire.Comptime.rivalName 13676194847161846421

MojoGrimoire.Comptime.Rival.markers 11876418133872436731

MojoGrimoire.Comptime.chooseRival 4349338463684746532

MojoGrimoire.Comptime.chosenRival 3634744230457656210

MojoGrimoire.Comptime.Own 16539944587856765676

MojoGrimoire.Comptime.ownSignatures 4501607806284670426

MojoGrimoire.Comptime.Own.unnamed 8096578006951268727

MojoGrimoire.Comptime.Own.repeats 6491590056294765518

MojoGrimoire.Comptime.Own.markerKey 4253624153197689294

MojoGrimoire.Comptime.throughTrait 5646401120625771708
MojoGrimoire.Comptime.noRival 966653924983077668

MojoGrimoire.Comptime.functionBound? 4569933937450860164

MojoGrimoire.Comptime.Rival.wider 17554993593642118164

MojoGrimoire.Comptime.widerCost 7250618412998028102

MojoGrimoire.Comptime.telling 1739637887160614711

MojoGrimoire.Comptime.misfitCall 16613935837424949163

MojoGrimoire.Comptime.Own.giver 9896307662240161252

MojoGrimoire.Comptime.notingBrackets 4075514312675487772

MojoGrimoire.Comptime.checkedKey 9684905032716205755

```
