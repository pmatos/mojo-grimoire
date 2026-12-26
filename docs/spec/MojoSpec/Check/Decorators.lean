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
own, which comes later: after the body of its function or method, or at the end of
the declaration of its struct or trait.

:::readable MojoGrimoire.Check.Decorated MojoGrimoire.Check.argCount MojoGrimoire.Check.knownDecorators
*Definition: what a decorator stands on.*

```grammar MojoGrimoire.Check.Decorated
o
function  \mathsf{function}
method    \mathsf{method}
struct    \mathsf{struct}
caseType  \mathsf{caseType}
trait     \mathsf{trait}
constant  \mathsf{constant}
```

A function and a method know `@always_inline`, `@no_inline`, `@inline`,
`@doc_hidden`, `@export`, `@staticmethod`, `@implicit` and
`@parameter`. A struct knows `@doc_hidden`, `@fieldwise_init`,
`@align`, `@register_passable` and `@explicit_destroy`, and so does an `enum` or a `union`. All of these,
a trait and a constant know `@deprecated`, `@stable` and `@unavailable`,
and a trait `@explicit_destroy`. To know a
decorator is not to accept it.
:::

:::readable MojoGrimoire.Check.versionText MojoGrimoire.Check.checkStable MojoGrimoire.Check.useDecorators MojoGrimoire.Check.checkUse
*Rule: who may use a declaration.* `@deprecated`, `@stable` and `@unavailable` say who
may use a declaration, and it has at most one of them (`checkDecorators`).
`@stable` stands alone or as `@stable(since="v")`, where $`v` is a version: numbers with
`.` between them, of which the last may be a pre-release, such as `2.0rc1`. It changes
nothing. `@unavailable` stands on a function or a method, with the argument of
`@deprecated`. Any use of such a function is an error (`instCall`).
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
`@align(n)` takes a power of two from 1 to $`2^{29}`; a string or a $`\mathsf{Bool}` there
is `missingMethod`, and an undeclared name `unknownVariable`. An alignment that needs
more than integers and constants to compute is taken as it stands.
`@register_passable` is `invalidDecorator`: the trait of that name replaces it.
The decorators of an `enum` or a `union` follow the same rule, but `@fieldwise_init`
is `invalidDecorator` there.
:::

:::readable MojoGrimoire.Check.checkDecorators MojoGrimoire.Check.checkUnknownDecorators MojoGrimoire.Check.constantDecorators
*Rule: the order of the errors.* Of the decorators that Mojo knows, the last
written with an error gives the error of the declaration. Only when none has one
is a decorator that Mojo does not know an error, again the last written (`unknownDecorator`). Every decorator
of a trait or a constant but `@deprecated` and `@stable`, and `@explicit_destroy` of a
trait, is `invalidDecorator`, an error of the first kind. The list of traits is
checked with `@explicit_destroy` (`checkExplicitDestroy`).
After the errors of single decorators come two of `@deprecated`, `@stable` and
`@unavailable` on one declaration, and the body of an `@unavailable` function that is
not `...` (`unfitBody`).
:::

:::readable MojoGrimoire.Check.unknownDecorator MojoGrimoire.Check.misfitArg MojoGrimoire.Check.misfitDecorator MojoGrimoire.Core.DecoratorArg.key?
*Rule: a decorator that is an expression.* Mojo takes a decorator that it does not know as an
expression, and its error is the first of these that holds: a name in it that nothing
declares, `unknownVariable`; in `@x.a`, an attribute that $`x` lacks, `unknownAttribute`; in `@f(…)`,
arguments that do not bind to the parameters of the function $`f`, or a text for a number,
`typeMismatch`, and a struct with `@fieldwise_init` that is given another number of values
than it has fields, `noMatchingInit`. A text has no call, so `@"a"()` is `missingMethod`. An expression without an
error is still no decorator, `invalidDecorator`.
:::

:::readable MojoGrimoire.Check.dropBrackets MojoGrimoire.Check.decoratorsOf MojoGrimoire.Check.declaresName MojoGrimoire.Check.decoratorErrors MojoGrimoire.Check.unknownDecorators MojoGrimoire.Check.allDecorators MojoGrimoire.Check.bodyDecorators MojoGrimoire.Check.isUnavailable
*Definition: the decorators of a declaration.* A program keeps the decorators of
a function under its name, those of a method $`m` of $`S` as `S.m`, and those of a
struct or a trait under its name. An instance of a generic function has the
decorators of the function, and the body of an initializer those written before it. A name declares something when a declaration of the
program or of the prelude has it.
:::

:::readable MojoGrimoire.Check.repeatedMethod
*Rule: a method declared twice.* The decorators of the second declaration are checked before the declaration is
found to be a `duplicate`.
:::

```pins
MojoGrimoire.Check.Decorated 13283336215887437021

MojoGrimoire.Check.argCount 810996435851972939

MojoGrimoire.Check.knownDecorators 9867664410929258548

MojoGrimoire.Check.checkDeprecated 17121643070000614716

MojoGrimoire.Check.checkLevel 15209398518269545915

MojoGrimoire.Check.checkFunctionDecorator 6684400813210419746

MojoGrimoire.Check.checkStructDecorator 9456885645109286898

MojoGrimoire.Check.checkDecorators 9945162416010407902

MojoGrimoire.Check.checkUnknownDecorators 14110285200915327998

MojoGrimoire.Check.dropBrackets 17245122336480503354

MojoGrimoire.Check.decoratorsOf 4733282789560519710

MojoGrimoire.Check.declaresName 9093178513218998377

MojoGrimoire.Check.decoratorErrors 8587255236499080678

MojoGrimoire.Check.unknownDecorators 7863319782648542256

MojoGrimoire.Check.allDecorators 3953885764855365139

MojoGrimoire.Check.versionText 6494666552917305082

MojoGrimoire.Check.checkStable 12813273959613503916

MojoGrimoire.Check.useDecorators 9299761002714523807

MojoGrimoire.Check.checkUse 5972264552045869373

MojoGrimoire.Check.constantDecorators 9257803450199877072

MojoGrimoire.Check.bodyDecorators 14472742461488270538

MojoGrimoire.Check.isUnavailable 1819231874130808933

MojoGrimoire.Check.unknownDecorator 10386192661431211206

MojoGrimoire.Check.misfitDecorator 10286195677927249348

MojoGrimoire.Core.DecoratorArg.key? 5153760522767258462

MojoGrimoire.Check.misfitArg 13719989310365140195

MojoGrimoire.Check.repeatedMethod 6146103136536752221
```
