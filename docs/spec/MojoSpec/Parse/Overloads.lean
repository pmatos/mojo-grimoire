import VersoManual
import MojoGrimoire.Parse.Overloads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.Overloads` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Overloads the subset keeps: readable blocks" =>

:::moduleDocs
:::

Two free functions, or two methods of one struct, may share a name: Mojo
takes them as overloads, unless they are a redefinition. The subset keeps
the overloads of a free function and of a method that a program calls by
its name; each declaration then stands under a name of its own (`f`,
`f$1`, …), and each call of the name names the declaration it runs, as
the section "Overload resolution" picks it.

:::readable MojoGrimoire.Parse.Declared.memResult MojoGrimoire.Parse.Declared.distinct MojoGrimoire.Parse.pairwiseDistinct
*Definition: redefinitions.* Two declarations whose signatures match
(`Declared.signature`, the section on the declarations of one name) may
still differ in their results. The result of a declaration is the type of its `out`
parameter, but an `out self`, named with that parameter's name, or else
the type of its `-> T`, with no name. Two declarations of one name in
one scope are distinct when their signatures differ, or when both
results are of types neither `None` nor used by value, such as
$`\mathsf{Int}`, under two names, one of which may be the result's:
`def f() -> S` and `def f(out r: S)` are distinct, and so are
`def f() -> T` and `def f(out r: S)`, and `def f(out r: S)` and
`def f(out q: T)`. Any other two are a redefinition, such as
`def f(x: Int)` and `def f(mut y: Int)`, `def f() -> T` and
`def f() -> S`, `def f(out r: S)` and `def f(out r: T)`,
`def f() -> Int` and `def f(out r: Int)`, or `def f()` and
`def f(out r: S)`: Mojo reports "redefinition of function 'f' with
identical signature", or that it "cannot overload on return type" or on
argument conventions.
:::

:::readable MojoGrimoire.Parse.Declared.fieldwiseOf MojoGrimoire.Parse.Declared.repeatsFieldwise MojoGrimoire.Parse.overloads (pin := MojoGrimoire.Check.methodOnlyOperator)
*Definition: overloads.* The declarations of a repeated name are
overloads when each is valid alone, no two are a redefinition, none
repeats the initializer that `@fieldwise_init` synthesizes, with `Self`
as the struct in both the field types and the explicit parameter types
(`MojoGrimoire.Check.repeatsFieldwise`), and the name is
no free `main`, `__init__`, `__deinit__` or operator name reserved for methods
(`methodOnlyOperator`), no struct's, no destructor's
(`__deinit__` or `__del__`), no field's of the method's struct, and not
that of a method of a struct declared twice.
:::

:::readable MojoGrimoire.Parse.resolvedName MojoGrimoire.Parse.supportedOverloads
*Definition: the overloads the subset keeps.* The subset keeps the
overloads of a free function, but `print`, `len` and `range`, whose
names are the standard library's too, and of a method, but one that the
language calls by an operator, a subscript, a test, a call of a value, a
construction or a copy. These methods have a special name `__m__`
or `copy`. Multiple explicit initializers remain outside the subset.
:::

:::readable MojoGrimoire.Parse.OverloadGroup MojoGrimoire.Parse.groupOf MojoGrimoire.Parse.overloadGroups MojoGrimoire.Parse.renameDecls MojoGrimoire.Parse.renameOverloads

```grammar MojoGrimoire.Parse.OverloadGroup
g
owner  \mathsf{owner}
base   \mathsf{base}
```

*Definition: the names of overloads.* An overload set of the program is
its scope, the name it was written with, and its declarations in the
order of the file, each under a name of its own: the first keeps the
name `f`, and the $`i`-th after it is `f$i`
(`MojoGrimoire.Core.overloadName`). The program's sets are those of each
free function and each method of each struct that are kept, and the
program under those names has each declaration of a set renamed, in
place, so that the order of its declarations is the same.
:::

:::readable MojoGrimoire.Parse.callCandidates
*Rule for construction.* When a struct has one explicit initializer and
a distinct initializer from `@fieldwise_init`, a call of the struct name
chooses between the two. The explicit initializer takes the parameters
after `out self`. For overload resolution, the synthesized initializer
takes one parameter per field in order, `imm` for types passed by value
and `var` for the others. Both give the same struct type. A tie is an
ambiguous call of `__init__`. For example,
with an `Int` field and an explicit `ref Int` parameter, an `Int` variable
selects the synthesized initializer. With a `List[Int]` field and a
`ref List[Int]` parameter, a list variable selects the explicit initializer
and a transfer selects the synthesized one.
:::

:::readable MojoGrimoire.Parse.untypedList MojoGrimoire.Parse.TyEnv.knownLeaves MojoGrimoire.Parse.TyEnv.knownLeavesAll MojoGrimoire.Parse.constantArg MojoGrimoire.Parse.TyEnv.refResult MojoGrimoire.Parse.TyEnv.resArg MojoGrimoire.Parse.TyEnv.reusedArgs MojoGrimoire.Parse.TyEnv.overloadCall
*Rule: a call of overloads.* A call of an overloaded name, `f(…)` of a
free function, `p.m(…)` of a method, its receiver first, or `S.m(…)` of
a method of the struct `S`, gives of each argument its type, whether it
is a place that may change, as one of a variable that may does, and an
$`\mathsf{Int}` element of any $`\mathsf{Int}`, a value or a
transfer, a call that returns a reference being a place, which may
change when what it points into may,
for a list literal with no type of its own, the types it fits, and
whether it is a constant (`constantArg`). When each argument
has a type, the call names the declaration that
fits best, with its arguments inferred for that declaration's parameters,
and has its result; when none fits, the call is no matching function, or
no matching method for `p.m(…)`; and when two fit equally well, the call
is ambiguous. A list literal with no type of its own has one when each of its
elements, at any depth, but such a literal, has a type
(`TyEnv.knownLeaves`), so that `[]` and `[[], [1]]` take part, and
`[1, nope]` does not. When an argument has no type, as one with an
error has, the call names the first declaration, and the argument's
error comes first. An
argument is inferred once: for the declaration chosen, a list literal
with no type of its own takes the type of its parameter as it would
have, had it expected it from the start (`TyEnv.retype`). A place that
remains a place keeps its inferred indices, including when a different
argument prevents selection. A getter passed to a `mut` or `ref`
parameter keeps its place. An index literal then takes the type
expected in a place. Extra arguments retain the types inferred
without any parameter expectations.
A call that no declaration fits, or that two fit equally well, is
rejected once its arguments are typed, as `noMatchingInit` or
`noMatchingMethod`, or as `ambiguousCall`.
:::

:::readable MojoGrimoire.Parse.runtimeIndex MojoGrimoire.Parse.unwrapIntLiteral MojoGrimoire.Parse.listSubscript (pin := MojoGrimoire.Parse.genericIndexArg)
*Definition: sequence calls.* A range's `__getitem__` and an array's
`unsafe_get` take a generic index. Each argument keeps the type
inferred without an expected type. A list's `index` accepts a
stop of type `None`. A literal `None` supplies the default. An expression
of that type runs for its effects before the search.
A call
`p.__getitem__(i)` of the getter of a list with one argument is the
subscript `p[i]`, and is checked and runs as the subscript does. With any
other number of arguments, the call fits none of the getter's overloads.
A list's `p.unsafe_get(i)` with an $`\mathsf{Int}` index names the same
element as the subscript. An index written as a literal of one
$`\mathsf{Int}`, `[e]`, is the $`\mathsf{Int}` `e`, at any depth.
A constant below zero after narrowing to $`\mathsf{Int}` still gives
an element reference. It stands as the one element of an integer
literal so that its bounds are checked only at run time. A call
with an index of another type stays a method call. In a call of any other
list method, the literals are those of `literalsInTurn`.
On an array, `p.__getitem__(i)` is the
subscript `p[i]` with an index that is read only when the program runs:
a constant index stands as the one element of an $`\mathsf{Int}`
literal, which is not computed beforehand, so one out of range fails as
the program runs. An array's `p.unsafe_get(i)` stays a call, its
arguments as they are with no type expected, since its parameter takes
any `Indexer` and no list literal converts to one, and so does the
argument of `concat` or `extend` except for a list literal, which is typed
against its parameter. Every other argument is typed against the parameter it is
passed to. Each argument is typed once.
:::

:::readable MojoGrimoire.Parse.sequenceMethodName
*Definition: names of sequence methods.* On a list, `extend` selects
its overload by the type of its argument. A list literal takes the
list's type. An array selects the span overload, whose name carries the
length. An `Int` selects the scalar overload on a list of `Int`s. A call
$`p.\mathtt{concat}(b)` on an array whose argument is an array of $`j`
elements, or a list literal of $`j` elements, is named with $`j`, since
its signature depends on it. A call of an array's `unsafe_get` is named
apart from a list's, since it gives a reference into the array where a
list's that stays a call gives a copy of its element. The name of a slice
records which of its parts have the type `None` (`sliceName`).
:::

```pins
MojoGrimoire.Parse.unwrapIntLiteral 12159270109741227914

MojoGrimoire.Parse.Declared.memResult 14917122435060763740

MojoGrimoire.Parse.Declared.distinct 196119042476892869

MojoGrimoire.Parse.pairwiseDistinct 825425689047040393

MojoGrimoire.Parse.Declared.fieldwiseOf 8984692800729364840

MojoGrimoire.Parse.Declared.repeatsFieldwise 986001783760983339

MojoGrimoire.Parse.overloads 14757549361142457184

MojoGrimoire.Check.methodOnlyOperator 14427092937551693376

MojoGrimoire.Parse.resolvedName 18350974381995496180

MojoGrimoire.Parse.supportedOverloads 1436090298834957254

MojoGrimoire.Parse.OverloadGroup 12755788902898043509

MojoGrimoire.Parse.groupOf 1318028020456326864

MojoGrimoire.Parse.overloadGroups 7425645932809345239

MojoGrimoire.Parse.renameDecls 1166936180641707990

MojoGrimoire.Parse.renameOverloads 10818320851107756477

MojoGrimoire.Parse.callCandidates 10439748794791045299

MojoGrimoire.Parse.untypedList 11952922958214802034

MojoGrimoire.Parse.TyEnv.knownLeaves 12370775003701582946

MojoGrimoire.Parse.TyEnv.knownLeavesAll 15463362106766339008

MojoGrimoire.Parse.constantArg 10166158023542059334

MojoGrimoire.Parse.TyEnv.refResult 13520721378280132895

MojoGrimoire.Parse.TyEnv.resArg 5618543600858282971

MojoGrimoire.Parse.TyEnv.reusedArgs 1780076174192839950

MojoGrimoire.Parse.TyEnv.overloadCall 10305862757536878576

MojoGrimoire.Parse.listSubscript 4580789257231059101

MojoGrimoire.Parse.runtimeIndex 12335611687646492295

MojoGrimoire.Parse.sequenceMethodName 1055608536549073761

MojoGrimoire.Parse.genericIndexArg 13740909591431573889
```
