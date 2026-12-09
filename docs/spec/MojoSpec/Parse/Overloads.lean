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

:::moduleDocs (fingerprint := "14176245923908454831")
:::

Two free functions, or two methods of one struct, may share a name: Mojo
takes them as overloads, unless they are a redefinition. The subset keeps
the overloads of a free function and of a method that a program calls by
its name; each declaration then stands under a name of its own (`f`,
`f$1`, …), and each call of the name names the declaration it runs, as
the section "Overload resolution" picks it.

:::readable MojoGrimoire.Parse.Declared.ty MojoGrimoire.Parse.Declared.signature MojoGrimoire.Parse.Declared.memResult MojoGrimoire.Parse.Declared.distinct MojoGrimoire.Parse.pairwiseDistinct MojoGrimoire.Parse.Declared.sameName (fingerprint := "16237771849813239675")
*Definition: redefinitions.* The signature of a declaration is the type,
with `Self` as its struct, and the kind of convention of each of its
parameters but the `out` ones: `imm` and `mut` are one kind, `var` and
`deinit` another, and `ref` a third. Its result is the type of its `out`
parameter, but an `out self`, named with that parameter's name, or else
the type of its `-> T`, with no name; a result of `None`, or of a type
used by value, such as $`\mathsf{Int}`, compares by its type alone, and
another by its type and its name. Two declarations of one name in one
scope are distinct when their signatures differ, or when their results
are of one type, not used by value, under two names, one of which may be
the result's: `def f() -> S` and `def f(out r: S)` are distinct, and so
are `def f(out r: S)` and `def f(out q: S)`. Any other two are a
redefinition, such as `def f(x: Int)` and `def f(mut y: Int)`, or
`def f() -> Int` and `def f(out r: Int)`, or `def f()` and
`def f(out r: S)`: Mojo reports "redefinition of function 'f' with
identical signature", or that it "cannot overload on return type" or on
argument conventions.
:::

:::readable MojoGrimoire.Parse.Declared.selfValid MojoGrimoire.Parse.Declared.valid (fingerprint := "5740270873522200749")
*Definition: a declaration valid alone.* Before Mojo compares a
declaration with another of its name, it requires that its parameters
have distinct names; that its parameters and its result have types of the
program, which `Self` outside a struct, `List[None]` and a function are
not; that it has one `out` parameter at most, and none beside a result; a
`deinit` parameter only in a method, of its struct's type; a later `out
self` only in `__init__`; a method's first parameter its `self`, of its
struct's type, `out` in `__init__`, and of another convention elsewhere,
or `out` with no result and a parameter after it of the struct's type,
which is its self argument (`selfValid`); an origin that names
parameters passed as locations; and an operator method of its operator's
number of operands. Where validation is stricter than this in one of
them, the name keeps validation's error.
:::

:::readable MojoGrimoire.Parse.Declared.fieldwiseOf MojoGrimoire.Parse.Declared.repeatsFieldwise MojoGrimoire.Parse.overloads (fingerprint := "2472684021556734606")
*Definition: overloads.* The declarations of a repeated name are
overloads when each is valid alone, no two are a redefinition, none
repeats the initializer that `@fieldwise_init` synthesizes, with `Self`
as the struct (`MojoGrimoire.Check.repeatsFieldwise`), and the name is
no free `main`, `__init__` or `__deinit__`, no struct's, no destructor's
(`__deinit__` or `__del__`), no field's of the method's struct, and not
that of a method of a struct declared twice.
:::

:::readable MojoGrimoire.Parse.resolvedName MojoGrimoire.Parse.supportedOverloads (fingerprint := "2082090573394793756")
*Definition: the overloads the subset keeps.* The subset keeps the
overloads of a free function, but `print`, `len` and `range`, whose
names are the standard library's too, and of a method, but one that the
language calls by an operator, a subscript, a test, a call of a value, a
construction or a copy: a special name `__m__`, initializers included,
or `copy`.
:::

:::readable MojoGrimoire.Parse.OverloadGroup MojoGrimoire.Parse.groupOf MojoGrimoire.Parse.overloadGroups MojoGrimoire.Parse.renameDecls MojoGrimoire.Parse.renameOverloads (fingerprint := "2486686093403273382")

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

:::readable MojoGrimoire.Parse.emptyLiteral MojoGrimoire.Parse.emptyLiterals MojoGrimoire.Parse.TyEnv.resArg MojoGrimoire.Parse.reusedArgs MojoGrimoire.Parse.TyEnv.overloadCall MojoGrimoire.Parse.ambiguousOverloads (fingerprint := "13342027439702134654")
*Rule: a call of overloads.* A call of an overloaded name, `f(…)` of a
free function, `p.m(…)` of a method, its receiver first, or `S.m(…)` of
a method of the struct `S`, gives of each argument its type, whether it
is a place that may change, a value or a transfer, a call that returns a
reference into what may change being a place that may, and, for a list
literal with no type of its own, the types it fits. When each argument
has a type, the call names the declaration that
fits best, with its arguments inferred for that declaration's parameters,
and has its result; when none fits, the call is no matching function, or
no matching method for `p.m(…)`; and when two fit equally well, the call
is ambiguous. A list literal with no type and no error, such as `[]`
(`emptyLiteral`), fits any list. When another argument has no type, as
one with an error has, the call names the first declaration, and the
argument's error comes first. An
argument that is a call, or a method call, is the same for each
declaration, and is not inferred again for the one chosen.
The overloaded names that a call names ambiguously are outside the
subset.
:::
