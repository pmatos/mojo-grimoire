import VersoManual
import MojoGrimoire.Comptime.KnownMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members that a trait fixes: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.fixedMember? MojoGrimoire.Comptime.holdsFixed MojoGrimoire.Comptime.givenLiteral? MojoGrimoire.Comptime.refuseFixed MojoGrimoire.Comptime.refuseAssigned
*Rule: a literal for a member that a trait fixes.* With `comptime E = Int` in a
trait, `T.E` is an `Int` in generic code, but a literal of a number does not
convert to it: `var a: T.E = 3`, `return 3` and `a = 3` are `typeMismatch`, also
with `-3` and `3 + 4`. `True`, `Int(3)` and a constant that was declared with its type are
`typeAsValue` there. A value of the run converts. A list or an `Optional` of `T.E` is
not made of single values at all, nor as `[]`, which is `unprovenConstraint`; `List[T.E]()` makes an empty one. The
argument of a call converts as it does for `Int`.
:::

:::readable MojoGrimoire.Comptime.needsNothing MojoGrimoire.Comptime.refuseHeld
*Rule: a list of such members.* `List[T.E]` is a list of a type of which nothing
is known. A method that asks something of the elements, as `append`, `copy` and
`pop` do, is `unprovenConstraint`. An element can be read and replaced, and the
list has a length and can be gone through.

A function without its parameters has no methods, `unknownAttribute`. A slice in its brackets, `f[0:1]`, is
`typeMismatch`, after an unknown name in the slice. A generic type without them is not
copied by `Box.copy()`: that is `notCopyable` when its values cannot be copied, and otherwise `arityMismatch`.
:::

:::readable MojoGrimoire.Comptime.namesOpenFunction MojoGrimoire.Comptime.hasNoPlace
*Rule: values with no place to leave.* An argument of a pack cannot be transferred by its index,
and neither can a member of the expected type, `.a^` or `.f()^`: `transferFromElement`. So is a function
without its parameters in brackets, `f^`, and a method that nothing calls, `x.m^`.
:::

:::readable MojoGrimoire.Comptime.seenAs MojoGrimoire.Comptime.lackedBy MojoGrimoire.Comptime.withSeen
*Rule: what a variable lacks.* What a method of a trait gives as `Self.E` has the
bounds that this trait knows. A variable without a type that takes it has the same
bounds, and so have the elements of a list that the method gives. Such a list does
not convert to a list whose elements have more bounds.
:::

:::readable MojoGrimoire.Comptime.refuseDouble
*Rule: to call a method that two traits give.* Such a method is an error of the
struct, which has none of its own. A function that calls it on a value of the
struct has this error where the call stands. A call of another method does not.
:::

:::readable MojoGrimoire.Comptime.callMember
*Rule: to call a member of a type parameter.* `T.E(3)` is `noMatchingInit` when a
trait fixes `E` as the type of a number. A member that a trait asks for as a
function cannot be called through the type parameter: `noMatchingMethod`.
:::

:::readable MojoGrimoire.Comptime.calledType?
*Rule: a type that a value names.* A member of the type of a value may be a type itself, as `T` of a list. A call
of it, `xs.T(4)`, makes a value of that type.
:::

```pins

MojoGrimoire.Comptime.fixedMember? 3352600907689455275

MojoGrimoire.Comptime.holdsFixed 14639421964727322822

MojoGrimoire.Comptime.givenLiteral? 5715690197326923818

MojoGrimoire.Comptime.refuseFixed 5813726373158839606

MojoGrimoire.Comptime.refuseAssigned 4153661427887776454

MojoGrimoire.Comptime.needsNothing 4778525440840766300

MojoGrimoire.Comptime.refuseHeld 12825491199965755362

MojoGrimoire.Comptime.seenAs 10787171832595163980

MojoGrimoire.Comptime.lackedBy 9721836236502826513

MojoGrimoire.Comptime.withSeen 2516553664058957047

MojoGrimoire.Comptime.refuseDouble 3526116226192317475

MojoGrimoire.Comptime.callMember 12337685114403764304

MojoGrimoire.Comptime.hasNoPlace 13034106815088156628

MojoGrimoire.Comptime.namesOpenFunction 17481570229116666270

MojoGrimoire.Comptime.calledType? 14487167420698192922
```
