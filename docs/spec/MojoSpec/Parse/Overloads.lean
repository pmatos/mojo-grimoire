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

:::readable MojoGrimoire.Parse.TyEnv.coveredBinding
*Definition: the loops a binding covers.* `for var` and `for ref` are in
the subset over a range, `for var` over a list or an array, and `for ref`
over a list or an array that the loop borrows, a place or a reference that a
call returns.
:::

:::readable MojoGrimoire.Parse.untypedList MojoGrimoire.Parse.TyEnv.knownLeaves MojoGrimoire.Parse.TyEnv.knownLeavesAll MojoGrimoire.Parse.constantArg MojoGrimoire.Parse.TyEnv.refResult MojoGrimoire.Parse.TyEnv.setterSubscript MojoGrimoire.Parse.TyEnv.resArg MojoGrimoire.Parse.TyEnv.reusedArgs MojoGrimoire.Parse.TyEnv.overloadCall MojoGrimoire.Parse.elementMethod MojoGrimoire.Parse.TyEnv.elementCall
*Rule: a call of overloads.* A call of an overloaded name, `f(…)` of a
free function, `p.m(…)` of a method, its receiver first, or `S.m(…)` of
a method of the struct `S`, gives of each argument its type, whether it
is a place that may change, as one of a variable that may does, and an
$`\mathsf{Int}` element of any $`\mathsf{Int}`, a value or a
transfer, a call that returns a reference being a place, which may
change when what it points into may, and a subscript of a struct that
declares a setter being a place, which may change when its receiver may
(`TyEnv.setterSubscript`): `h(s[0])` picks `h(x: Int)` over
`h(var x: Int)`, where with no setter the call is ambiguous,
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
argument prevents selection. A getter passed to a `ref` parameter keeps
its place, and one passed `mut` stays a call of a struct's getter, as
with one declaration. An index literal then takes the type
expected in a place. Extra arguments retain the types inferred
without any parameter expectations.
A call that no declaration fits, or that two fit equally well, is
rejected once its arguments are typed, as `noMatchingInit` or
`noMatchingMethod`, or as `ambiguousCall`.

A method of the element that a struct's getter gives, `u[0].bump()`, is
a call of the element's method with the getter's call as its receiver
(`elementMethod`), of the overload that fits best, or of its one
declaration (`TyEnv.elementCall`): a `mut self` is then stored back by
the setter, or is the reference that a getter with no setter returns.
`None`, and a value of the type $`T`, fit a parameter of the type
`Optional[T]` by a conversion, so a declaration that takes a $`T` fits better.
:::

```pins
MojoGrimoire.Parse.Declared.memResult 14917122435060763740

MojoGrimoire.Parse.Declared.distinct 196119042476892869

MojoGrimoire.Parse.pairwiseDistinct 825425689047040393

MojoGrimoire.Parse.Declared.fieldwiseOf 8984692800729364840

MojoGrimoire.Parse.Declared.repeatsFieldwise 986001783760983339

MojoGrimoire.Parse.overloads 14757549361142457184

MojoGrimoire.Check.methodOnlyOperator 8777446190156269957

MojoGrimoire.Parse.resolvedName 18350974381995496180

MojoGrimoire.Parse.supportedOverloads 1436090298834957254

MojoGrimoire.Parse.OverloadGroup 12755788902898043509

MojoGrimoire.Parse.groupOf 1318028020456326864

MojoGrimoire.Parse.overloadGroups 7425645932809345239

MojoGrimoire.Parse.renameDecls 1166936180641707990

MojoGrimoire.Parse.renameOverloads 7629633770185042987

MojoGrimoire.Parse.callCandidates 9944157725245651464

MojoGrimoire.Parse.untypedList 15638051525969570892

MojoGrimoire.Parse.TyEnv.knownLeaves 6886159214892663207

MojoGrimoire.Parse.TyEnv.knownLeavesAll 15463362106766339008

MojoGrimoire.Parse.constantArg 17596087116880193402

MojoGrimoire.Parse.TyEnv.refResult 6470671071448787362

MojoGrimoire.Parse.TyEnv.resArg 5488158245735915777

MojoGrimoire.Parse.TyEnv.reusedArgs 17024924550903442276

MojoGrimoire.Parse.TyEnv.overloadCall 7710417095399169455

MojoGrimoire.Parse.TyEnv.setterSubscript 888329112386544186

MojoGrimoire.Parse.elementMethod 7376749279166592936

MojoGrimoire.Parse.TyEnv.elementCall 15668000754307233645

MojoGrimoire.Parse.TyEnv.coveredBinding 4401261288359979779
```
