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
trait     \mathsf{trait}
```

A function and a method know `@always_inline`, `@no_inline`, `@inline`,
`@deprecated`, `@doc_hidden`, `@export`, `@staticmethod`, `@implicit` and
`@parameter`. A struct knows `@deprecated`, `@doc_hidden`, `@fieldwise_init`,
`@align` and `@register_passable`, and a trait `@deprecated`. To know a decorator
is not to accept it.
:::

:::readable MojoGrimoire.Check.checkDeprecated MojoGrimoire.Check.checkLevel MojoGrimoire.Check.checkFunctionDecorator
*Rule: the decorators of functions.* Every decorator of a function that gives an
inline level (`Decorator.level?`) gives the same one, and `@inline(.x)` with
another name $`x` is `unknownAttribute`. `@deprecated` has one argument: a reason,
a string, also as `reason="…"`, or `use=f`, where $`f` is a declaration.
`@doc_hidden` has none (`arityMismatch`). `@export` has at most a string, and
stands on no function with parameters in brackets. `@staticmethod`
stands on a method. `@implicit` stands on an initializer, and `@parameter` on no
function.
:::

:::readable MojoGrimoire.Check.checkStructDecorator
*Rule: the decorators of structs.* `@fieldwise_init` a second time is `duplicate`.
`@align(n)` takes a positive power of two, and a string there is `missingMethod`.
`@register_passable` is an error: the trait of that name replaces it.
:::

:::readable MojoGrimoire.Check.checkDecorators MojoGrimoire.Check.checkUnknownDecorators
*Rule: the order of the errors.* Of the decorators that Mojo knows, the last
written with an error gives the error of the declaration. Only when none has one
is a decorator that Mojo does not know an error, again the last written: its
name is `unknownVariable`, unless the name declares something. Every decorator
of a trait but `@deprecated` is an error of the first kind.
:::

:::readable MojoGrimoire.Check.dropBrackets MojoGrimoire.Check.decoratorsOf MojoGrimoire.Check.declaresName MojoGrimoire.Check.decoratorErrors MojoGrimoire.Check.unknownDecorators MojoGrimoire.Check.allDecorators
*Definition: the decorators of a declaration.* A program keeps the decorators of
a function under its name, those of a method $`m` of $`S` as `S.m`, and those of a
struct or a trait under its name. An instance of a generic function has the
decorators of the function. A name declares something when a declaration of the
program or of the prelude has it.
:::

```pins

MojoGrimoire.Check.Decorated 2365297727210946960

MojoGrimoire.Check.argCount 2224788494273263853

MojoGrimoire.Check.knownDecorators 3126493026946179126

MojoGrimoire.Check.checkDeprecated 16280501460266211945

MojoGrimoire.Check.checkLevel 7303114855053248715

MojoGrimoire.Check.checkFunctionDecorator 423909741928015367

MojoGrimoire.Check.checkStructDecorator 5186541910525488645

MojoGrimoire.Check.checkDecorators 10146840579295992688

MojoGrimoire.Check.checkUnknownDecorators 16952986043242883481

MojoGrimoire.Check.dropBrackets 15940569977535327236

MojoGrimoire.Check.decoratorsOf 10275260859648602075

MojoGrimoire.Check.declaresName 9008938865896289670

MojoGrimoire.Check.decoratorErrors 974637944321371535

MojoGrimoire.Check.unknownDecorators 3961390231843368628

MojoGrimoire.Check.allDecorators 11751883159134575558
```
