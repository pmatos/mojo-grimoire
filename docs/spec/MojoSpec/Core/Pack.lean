import VersoManual
import MojoGrimoire.Core.Pack
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameters that take any number of arguments: readable blocks" =>

:::moduleDocs
:::

The names of `*xs` and `**k`, and of the copies of a function that has one.

:::readable MojoGrimoire.Core.packName MojoGrimoire.Core.packOf? MojoGrimoire.Core.bareName MojoGrimoire.Core.packCopy MojoGrimoire.Core.copiedName MojoGrimoire.Core.standsForPack MojoGrimoire.Core.isPack
*Notation: a copy for each number of arguments.* A function `f` with `*xs`
stands for the functions `f*0`, `f*1`, `f*2` and so on, where `f*n` has the $`n`
parameters `xs*0` to `xs*(n-1)` in the place of `*xs`.
:::

:::readable MojoGrimoire.Core.keywordsMark MojoGrimoire.Core.keywordsOf? MojoGrimoire.Core.keywordsCopy MojoGrimoire.Core.keywordSlot
*Notation: a copy for each list of names.* A function `f` with `**k` stands for the
functions `f**`, `f**a`, `f**a,b` and so on. `f**a,b` has the parameters `k=a` and `k=b` in
the place of `**k`.
:::

:::readable MojoGrimoire.Core.packFirst MojoGrimoire.Core.packWritten
*Rule: the order of a call's steps.* The arguments of a call are evaluated in
the order of the text. Then those for `*xs` are converted and copied, in their
order, and after them the others, in the order of the parameters. Only a
receiver comes before them:

```
def f(l: A, *xs: A): ...

f(1, 7, A(8), 9)  # makes A(8), then A(7), A(9), and last A(1)
```
:::

:::readable MojoGrimoire.Core.valueMaker MojoGrimoire.Core.typeMark MojoGrimoire.Core.manyMark MojoGrimoire.Core.calledTy MojoGrimoire.Core.namedFunction MojoGrimoire.Core.brokenFunction
*Notation: such a function as a value.* A type such as `def(*Int) thin` stands for a struct, whose name
begins with `typeMark`, and the name of a function that takes any number of
arguments, used as a value, is a call of the function `valueMaker` names, which makes a value of that struct.
So does a type whose result is a reference, or one that names a type with `*xs`. `namedFunction` marks a conversion between two such types
that only the name of a function has, and no variable, and `brokenFunction` one that is an error.
:::

:::readable MojoGrimoire.Core.packTy MojoGrimoire.Core.packTyName? MojoGrimoire.Core.packSlot
*Notation: arguments of several types.* The function that a call of one with
`*a: *Ts` runs has the parameters `a*of0`, `a*of1` and so on, each with a type of
its own.
:::

:::readable MojoGrimoire.Core.gatherName MojoGrimoire.Core.isGather MojoGrimoire.Core.elementName MojoGrimoire.Core.packHeadCall MojoGrimoire.Core.packTypeName MojoGrimoire.Core.unpackCall
*Notation: helpers.* The names that the body of a copy uses: of the functions
that refer to all the arguments as one array and to one of them, of the type of
`xs`, `VariadicList`, and of `*e` in a call.
:::

:::readable MojoGrimoire.Core.calledSelf MojoGrimoire.Core.originMark MojoGrimoire.Core.typedSlot
These names stand for parts of a function's type that no program writes: the function itself, the origins in
brackets of its parameters, and the places of a pack's arguments.
:::

:::readable MojoGrimoire.Core.selfParameter MojoGrimoire.Core.keywordName
*Notation: a parameter that is named `self`.* An initializer whose `out` parameter has another name may have a parameter named `self`. It has the name `self__name` in the
abstract syntax, and a call still gives it by `self=`.
:::

```pins
MojoGrimoire.Core.selfParameter 1367982262345532497

MojoGrimoire.Core.keywordName 18227034178093399844

MojoGrimoire.Core.packName 5327705738439532417

MojoGrimoire.Core.packOf? 4405895769986287550

MojoGrimoire.Core.bareName 9905722731920043695

MojoGrimoire.Core.packCopy 17382308228421048027

MojoGrimoire.Core.standsForPack 6848530806666308876

MojoGrimoire.Core.isPack 16321634686748497815

MojoGrimoire.Core.packFirst 9364333919272035215

MojoGrimoire.Core.gatherName 7128263627819505471

MojoGrimoire.Core.isGather 700059286061199613

MojoGrimoire.Core.elementName 10198434328223922805

MojoGrimoire.Core.packHeadCall 10231512047337172588

MojoGrimoire.Core.packTypeName 1911976766942893577

MojoGrimoire.Core.unpackCall 14139926300881468070

MojoGrimoire.Core.packWritten 17025513296093632329

MojoGrimoire.Core.packTy 8158246071796452033

MojoGrimoire.Core.packTyName? 17205862736417845753

MojoGrimoire.Core.packSlot 5083834548287444863

MojoGrimoire.Core.keywordsMark 12840234602277006663

MojoGrimoire.Core.keywordsOf? 13185082364159550847

MojoGrimoire.Core.keywordsCopy 18286205697371888596

MojoGrimoire.Core.keywordSlot 7682238368389708932

MojoGrimoire.Core.valueMaker 3739478933923111107

MojoGrimoire.Core.typeMark 1431634094286904957

MojoGrimoire.Core.calledTy 10012174873324192694

MojoGrimoire.Core.namedFunction 3294326360927685681

MojoGrimoire.Core.manyMark 3496319396944109542

MojoGrimoire.Core.brokenFunction 1360220911435989094

MojoGrimoire.Core.calledSelf 1349534667264486311

MojoGrimoire.Core.originMark 4695075388380262115

MojoGrimoire.Core.typedSlot 5152372358419231601

MojoGrimoire.Core.copiedName 17217643069261495359

```
