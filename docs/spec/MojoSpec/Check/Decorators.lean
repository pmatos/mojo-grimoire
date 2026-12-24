import VersoManual
import MojoGrimoire.Check.Decorators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Decorators`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The errors of decorators: readable blocks" =>

:::moduleDocs
:::

A decorator that Mojo knows is checked with the signature of its function, or
with the declaration of its struct or trait. An unknown one is an error of its
own, which comes later.

:::readable MojoGrimoire.Check.Decorated MojoGrimoire.Check.argCount MojoGrimoire.Check.knownDecorators
*Definition: what a decorator stands on.*

```grammar MojoGrimoire.Check.Decorated
o
function  \mathsf{function}
method    \mathsf{method}
struct    \mathsf{struct}
caseType  \mathsf{caseType}
trait     \mathsf{trait}
```

A function and a method know `@always_inline`, `@no_inline`, `@inline`,
`@deprecated`, `@doc_hidden`, `@export`, `@staticmethod`, `@implicit` and
`@parameter`. A struct knows `@deprecated`, `@doc_hidden`, `@fieldwise_init`,
`@align`, `@register_passable` and `@explicit_destroy`, and so does an `enum` or a
`union`. A trait knows `@deprecated` and `@explicit_destroy`. To know a decorator
is not to accept it.
:::

:::readable MojoGrimoire.Check.checkDeprecated MojoGrimoire.Check.checkLevel MojoGrimoire.Check.checkFunctionDecorator
*Rule: the decorators of functions.* Every decorator of a function that gives an
inline level (`Decorator.level?`) gives the same one, and `@inline(.x)` with
another name $`x` is `unknownAttribute`. Where no other class is named here, a
decorator that breaks a rule is `invalidDecorator`. `@deprecated` has one argument: a reason,
a string, also as `reason="…"`, or `use=f`, where $`f` is a declaration.
`@doc_hidden` has none (`arityMismatch`). `@export` has at most a string, and
stands on no function with parameters in brackets. `@staticmethod`
stands on a method. `@implicit` stands on an initializer, and `@parameter` on no
function.
:::

:::readable MojoGrimoire.Check.checkStructDecorator
*Rule: the decorators of structs.* `@fieldwise_init` a second time is `duplicate`.
`@align(n)` takes a positive power of two, and a string there is `missingMethod`.
`@register_passable` is `invalidDecorator`: the trait of that name replaces it.
The decorators of an `enum` or a `union` follow the same rule, but `@fieldwise_init`
is `invalidDecorator` there.
:::

:::readable MojoGrimoire.Check.checkDecorators MojoGrimoire.Check.checkUnknownDecorators
*Rule: the order of the errors.* Of the decorators that Mojo knows, the last
written with an error gives the error of the declaration. Only when none has one
is a decorator that Mojo does not know an error, again the last written: its
name is `unknownVariable`, or `invalidDecorator` when the name declares something. Every decorator
of a trait but `@deprecated` and `@explicit_destroy` is `invalidDecorator`, an
error of the first kind. The list of traits is checked with `@explicit_destroy`
(`checkExplicitDestroy`).
:::

:::readable MojoGrimoire.Check.dropBrackets MojoGrimoire.Check.decoratorsOf MojoGrimoire.Check.declaresName MojoGrimoire.Check.decoratorErrors MojoGrimoire.Check.unknownDecorators MojoGrimoire.Check.allDecorators
*Definition: the decorators of a declaration.* A program keeps the decorators of
a function under its name, those of a method $`m` of $`S` as `S.m`, and those of a
struct or a trait under its name. An instance of a generic function has the
decorators of the function. A name declares something when a declaration of the
program or of the prelude has it.
:::

```pins

MojoGrimoire.Check.Decorated 5198915194629576282

MojoGrimoire.Check.argCount 810996435851972939

MojoGrimoire.Check.knownDecorators 5060777389061376088

MojoGrimoire.Check.checkDeprecated 17121643070000614716

MojoGrimoire.Check.checkLevel 13949303861331319019

MojoGrimoire.Check.checkFunctionDecorator 1152779041886499387

MojoGrimoire.Check.checkStructDecorator 15301439322960681983

MojoGrimoire.Check.checkDecorators 17694731861706459889

MojoGrimoire.Check.checkUnknownDecorators 7016604834146267214

MojoGrimoire.Check.dropBrackets 17245122336480503354

MojoGrimoire.Check.decoratorsOf 4733282789560519710

MojoGrimoire.Check.declaresName 1300011192180682797

MojoGrimoire.Check.decoratorErrors 8587255236499080678

MojoGrimoire.Check.unknownDecorators 4614688996249008021

MojoGrimoire.Check.allDecorators 3953885764855365139
```
