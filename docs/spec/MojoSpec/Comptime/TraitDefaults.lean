import VersoManual
import MojoGrimoire.Comptime.TraitDefaults
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Default values that a trait declares: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.traitGives MojoGrimoire.Comptime.filledFrom MojoGrimoire.Comptime.withTraitValues
*Rule: calls through a type parameter.* A body that takes a type parameter
`X: Tr` is checked once, against `Tr`. So a call `x.f()` or `X.f()` in it may
leave out what `Tr` gives a default value, and takes the value of `Tr`, also
when the method of the struct that runs declares another or none. A default
value that only the struct declares is of no use there: leaving out its argument
is `arityMismatch`. A call on a value of the struct itself takes the struct's
own default values.
:::

:::readable MojoGrimoire.Comptime.receiverTy MojoGrimoire.Comptime.withTraitBrackets
*Rule: brackets of a call through a type parameter.* The same holds for parameters
in brackets. When `Tr` asks for `m[n: Int = 2](self)`, the call `x.m()` takes 2,
whatever default value the struct's `m` has. Named arguments in brackets have the names
that `Tr` gives, and the struct may name its parameters otherwise.
:::

:::readable MojoGrimoire.Comptime.fitsTwo
*Rule: default values of two traits.* When `P` asks for `h(self, a: Int)` and `Q`
for `h(self, a: Int, b: Int = 3)`, the call `x.h(1)` for `x` of the type `X: P & Q`
is `ambiguousCall`.
:::

:::readable MojoGrimoire.Comptime.mixesStatic MojoGrimoire.Comptime.viaTraitName
*Rule: static methods through a trait.* A struct may have a static method and an
ordinary one of the same name. Where `x` has the type `X: Tr`, the call `x.f()`
runs the static one if `Tr` asks for a static `f`, and the other one if it does
not, whichever a call on a value of the struct itself runs. If `X` has two traits,
one that asks for each, `x.f()` runs the one that is not static.
:::

```pins
MojoGrimoire.Comptime.traitGives 3785093060603504028

MojoGrimoire.Comptime.mixesStatic 2349828869089079077

MojoGrimoire.Comptime.viaTraitName 1498520722923136330

MojoGrimoire.Comptime.filledFrom 3603307059324128900

MojoGrimoire.Comptime.withTraitValues 4320514557337467538

MojoGrimoire.Comptime.fitsTwo 9350815492837373265

MojoGrimoire.Comptime.receiverTy 1452441920775699653

MojoGrimoire.Comptime.withTraitBrackets 3640252283103362178
```
