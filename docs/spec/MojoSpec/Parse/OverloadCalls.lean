import VersoManual
import MojoGrimoire.Parse.OverloadCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of overloads: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.inPlace
*Definition: a value that has a place.* An argument has one when it names it or is a call that returns a reference. A list of
views that a method such as `split` gives is a value of its own, though its views show the text of the receiver.
:::

:::readable MojoGrimoire.Parse.vectorMark MojoGrimoire.Parse.valueCandidates MojoGrimoire.Parse.vectorMethodCall MojoGrimoire.Parse.untypedList MojoGrimoire.Parse.TyEnv.knownLeaves MojoGrimoire.Parse.TyEnv.knownLeavesAll MojoGrimoire.Parse.calledForReference MojoGrimoire.Parse.TyEnv.refResult MojoGrimoire.Parse.TyEnv.setterSubscript MojoGrimoire.Parse.TyEnv.typedArg MojoGrimoire.Parse.TyEnv.fillsLanes MojoGrimoire.Parse.TyEnv.resArg MojoGrimoire.Parse.TyEnv.knownBraces MojoGrimoire.Parse.TyEnv.reusedArgs MojoGrimoire.Parse.TyEnv.overloadCall MojoGrimoire.Parse.TyEnv.searchCall MojoGrimoire.Parse.elementMethod MojoGrimoire.Parse.TyEnv.elementCall
*Rule: a call of overloads.* A call of an overloaded name, `f(…)` of a
free function, `p.m(…)` of a method, static or not, its receiver first, or `S.m(…)` of
a method of the struct `S`, gives of each argument its type, whether it
is a place that may change, as one of a variable that may does, and an
$`\mathsf{Int}` element of any $`\mathsf{Int}`, a value or a
transfer, a call that returns a reference, also the call of a value whose `__call__` does, being a place, which may
change when what it points into may, unless it gives a view, which is a value,
and a subscript of a struct that
declares a setter being a place that may change, with any number of indices
(`TyEnv.setterSubscript`), and where the receiver may not, the setter's call is the error: `h(s[0])` picks `h(x: Int)` over
`h(var x: Int)`, where with no setter the call is ambiguous,
for a list literal with no type of its own, the types it fits,
whether it is a constant (`constantArg`), as `None` is, and one that a `var` parameter copies, and the types that it converts to:
those of optional values that hold it, views, but no `MutSpan` of a place that only reads, structs with an `@implicit`
initializer that takes it, and vectors that it fills. When each argument
has a type, the call names the declaration that
fits best, with its arguments inferred for that declaration's parameters,
and has its result; when none fits, the call is no matching function, or
no matching method for `p.m(…)`; and when two fit equally well, the call
is ambiguous. A list literal with no type of its own has one when each of its
elements, at any depth, but such a literal, has a type
(`TyEnv.knownLeaves`), so that `[]` and `[[], [1]]` take part, and
`[1, nope]` does not. A member with no type before it, `.c`, takes part too and fits
each parameter equally well, even if the type of one alone has a member $`c`:
`f(1, .MAX)` is decided by `1`. When an argument has no type, as one with an
error has, the call names the first declaration, and the argument's
error comes first. An
argument is inferred once: for the declaration chosen, a list literal
with no type of its own takes the type of its parameter as it would
have, had it expected it from the start (`TyEnv.retype`). A place that
remains a place keeps its inferred indices, including when a different
argument prevents selection. A getter passed to a `ref` parameter keeps
its place, and one passed `mut` stays a call of a struct's getter, as
with one declaration. An index literal then takes the type
expected in a place. Extra arguments retain the types inferred
without any parameter expectations.
A call that no declaration fits, or that two fit equally well, is
rejected once its arguments are typed, as `noMatchingInit` or
`noMatchingMethod`, or as `ambiguousCall`. `a in b` chooses in this way among several declarations of
`__contains__`, and evaluates $`a` first.

A method of the element that a struct's getter gives, `u[0].bump()`, is
a call of the element's method with the getter's call as its receiver
(`elementMethod`), of the overload that fits best, or of its one
declaration (`TyEnv.elementCall`): a `mut self` is then stored back by
the setter, or is the reference that a getter with no setter returns.
`None`, and a value of the type $`T`, fit a parameter of the type
`Optional[T]` by a conversion, so a declaration that takes a $`T` fits better. Braces of values, `{1, 2}`, fit a
tuple by a conversion too, so any other type that they fit is better (`TyEnv.resArg`).
A method that is an operation on vectors has one declaration, by the section on
expressions with vectors, and so has a method of a pointer that is made of others.
A list literal fits a number or a vector to whose lanes each of its values converts, whatever
their number: with a wrong number of values the call is `noMatchingInit`, and it is found late,
where the call runs.
:::

:::readable MojoGrimoire.Parse.literalBesideIndex MojoGrimoire.Parse.TyEnv.besideLiterals
*Rule: a literal beside a subscript.* In `f([x], m[k])`, where `f` has one declaration and takes an `Int` first, the literal is
built before the getter of `m[k]` is called, and stays a literal until then.
:::

:::readable MojoGrimoire.Parse.overloadedName?
*Rule: an overloaded function given to an overloaded function.* `app(h, 1)`, where both have several
declarations, tries each declaration of `app`. It fits when the type of its parameter chooses one of the
functions named `h`. If two declarations of `app` fit equally well, the call is ambiguous.
:::

:::readable MojoGrimoire.Parse.isElementBraces
*Rule: braces with elements.* Among several declarations a set or dictionary literal counts as a list literal does.
:::

```pins
MojoGrimoire.Parse.untypedList 2971266419241208922

MojoGrimoire.Parse.TyEnv.knownLeaves 10668272936315030910

MojoGrimoire.Parse.TyEnv.knownLeavesAll 4079804601524022496

MojoGrimoire.Parse.TyEnv.refResult 14681861349058650260

MojoGrimoire.Parse.TyEnv.resArg 9875699990319497753

MojoGrimoire.Parse.TyEnv.reusedArgs 2356957686698734920

MojoGrimoire.Parse.TyEnv.overloadCall 16083555305805072047

MojoGrimoire.Parse.TyEnv.setterSubscript 11144018957797993858

MojoGrimoire.Parse.elementMethod 15040961937332812256

MojoGrimoire.Parse.TyEnv.elementCall 10071980862215946999

MojoGrimoire.Parse.vectorMark 9525331593954097670

MojoGrimoire.Parse.valueCandidates 3388241808811070640

MojoGrimoire.Parse.vectorMethodCall 14925415610310487544

MojoGrimoire.Parse.TyEnv.typedArg 2751606058623179062

MojoGrimoire.Parse.TyEnv.knownBraces 10300014951580582259

MojoGrimoire.Parse.calledForReference 6887555438988961683

MojoGrimoire.Parse.overloadedName? 16553815118826008142

MojoGrimoire.Parse.isElementBraces 3200040807791180930

MojoGrimoire.Parse.TyEnv.searchCall 13662806696816604654

MojoGrimoire.Parse.TyEnv.inPlace 1444404176490226787

MojoGrimoire.Parse.literalBesideIndex 4051568840255655398

MojoGrimoire.Parse.TyEnv.besideLiterals 5019573937067385971

MojoGrimoire.Parse.TyEnv.fillsLanes 9163491613263498178
```
