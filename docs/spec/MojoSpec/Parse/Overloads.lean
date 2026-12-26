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
$`\mathsf{Int}`, under two names, one of which may be the result's. A default of a trait that stands beside a
method of the struct is distinct from it too. For example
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
overloads of a free function, which hide a function of the standard library
of the same name, such as `len`, and of a method, but one that the
language calls by a unary operator, a test, a conversion or a
copy. These methods have a special name `__m__` or `copy`. The initializers
of a struct are in the subset, and so are the methods `__enter__` and
`__exit__`, which a `with` calls, `__hash__`, `__iter__` and `__next__`, which a loop
calls, and those of a call of a value, of a subscript and of an attribute.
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
*Definition: what a call chooses among.* A call of a function's name chooses
among the declarations of that name, and a call of a struct's name among its
initializers when it has several. An `enum` or a `union` always makes this
choice, since a program does not see the initializer that its cases use.
A name that already says which initializer it is chooses among none.
:::

```pins
MojoGrimoire.Parse.Declared.memResult 11132317303470654128

MojoGrimoire.Parse.Declared.distinct 10954456914374041665

MojoGrimoire.Parse.pairwiseDistinct 2420756751560744417

MojoGrimoire.Parse.Declared.fieldwiseOf 6041039368217015655

MojoGrimoire.Parse.Declared.repeatsFieldwise 13371453581033467248

MojoGrimoire.Parse.overloads 11583705832682948278

MojoGrimoire.Check.methodOnlyOperator 93320746387488202

MojoGrimoire.Parse.resolvedName 5905661220499795295

MojoGrimoire.Parse.supportedOverloads 5993220464848462232

MojoGrimoire.Parse.OverloadGroup 12755788902898043509

MojoGrimoire.Parse.groupOf 8646421967222858058

MojoGrimoire.Parse.overloadGroups 5759898817441931864

MojoGrimoire.Parse.renameDecls 2936343014872744319

MojoGrimoire.Parse.renameOverloads 2273372508780619059

MojoGrimoire.Parse.callCandidates 6231691473266668766
```
