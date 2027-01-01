import VersoManual
import MojoGrimoire.Core.Keywords
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Core.Keywords` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Names of arguments and markers of parameters: readable blocks" =>

:::moduleDocs
:::

An argument given by keyword, `x=e`, names the parameter it is for. The
markers `/` and `*` in a parameter list say which parameters an argument may
name.

:::readable MojoGrimoire.Core.Markers MojoGrimoire.Core.Markers.keywordOnly
*Definition: the markers.* A parameter list may hold one `/` and, after it, one
`*`. Every parameter after `*` takes an argument by its name alone. A parameter
that is a reference may have an origin before its name, `ref [o] a: T`. With them
stand the facts of a declaration that has parameters in brackets, for the choice
among overloads: their number, how many of them take a closure only after a conversion, which parameters have the type that one of them
gives or that of a literal, how many arguments stand for `*a: *Ts`, the type of the values that `**k`
takes, whether it is an initializer declared `@implicit`, and whether a trait supplied
it as a default. For a struct, it is noted whether a claim makes it copyable.
:::

:::readable MojoGrimoire.Core.keywordPrefix MojoGrimoire.Core.keywordArg MojoGrimoire.Core.inBrackets MojoGrimoire.Core.keywordName? MojoGrimoire.Core.splitKeyword
*Definition: an argument given by keyword.* It is a name and a value. An
argument with no name is positional. A parameter of a function of the library that takes
its argument in brackets has a name that no program can write.
:::

:::readable MojoGrimoire.Core.Misbinding MojoGrimoire.Core.misboundCallee MojoGrimoire.Core.misbinding?
*Definition: why arguments do not bind.* A parameter with no default value has
no argument, a positional argument has no parameter, a keyword fills none, or
the call has `*e` where no parameter `*xs` takes it. A function that does not convert to a type of functions
though that type was chosen for it is another such error.
:::

:::readable MojoGrimoire.Core.viaMethod MojoGrimoire.Core.viaParts MojoGrimoire.Core.metView MojoGrimoire.Core.metParts?
*Definition: a method called through a type parameter.* The call names the
parameters of the method that the type parameter's bound declares, whatever the
names in the struct that stands for the type parameter. It runs a method that meets one of
those that the bound declares. Where the types of these hold compile-time code, such as `Self`, each method that
meets one is named with it.
:::

:::readable MojoGrimoire.Core.boundCallee MojoGrimoire.Core.boundName?
*Definition: a bound call.* A call whose arguments are bound names the one
declaration that it runs, even among overloads, and has an argument for each
parameter.
:::

:::readable MojoGrimoire.Core.indicesCall MojoGrimoire.Core.indices MojoGrimoire.Core.indexOf MojoGrimoire.Core.indices? MojoGrimoire.Core.boundIndicesCall MojoGrimoire.Core.isBoundIndices MojoGrimoire.Core.severalIndices
*Definition: several indices.* A subscript `s[i, j]`, or one with a keyword,
`s[j=1, i=2]`, holds all its indices as one. `s[i,]` is `s[i]`. Once they are bound, there is one
for each parameter of the getter, in its order.
:::

:::readable MojoGrimoire.Core.givenPrefix MojoGrimoire.Core.givenCallee MojoGrimoire.Core.givenNames
*Definition: a call that leaves parameters out.* A function of the library with
parameters that only a keyword reaches is called with the values of those that
the call names, after the others, and with their names.
:::

:::readable MojoGrimoire.Core.placeKeyword MojoGrimoire.Core.placeMark MojoGrimoire.Core.spotMark MojoGrimoire.Core.hiddenLocation MojoGrimoire.Core.placeOf
*Definition: a call with a place.* The place of an assert, such as `16:21` for the line and
the column, stands among those names behind a mark, and in the name of the function that
the call runs. The name of the file is left open, and written as `?.mojo`. A call without a
place has a `?` alone. A mark at the end of the name of the function tells that the call
gives a place itself. In a program that does not import `SourceLocation`, the type of that place
has a name that no program can write.
:::

```pins
MojoGrimoire.Core.Markers 16090253171837323334

MojoGrimoire.Core.Markers.keywordOnly 15329264047479022142

MojoGrimoire.Core.keywordPrefix 10676541165896481943

MojoGrimoire.Core.keywordArg 15898363713781004640

MojoGrimoire.Core.keywordName? 16904487811905388006

MojoGrimoire.Core.splitKeyword 17489638240860132040

MojoGrimoire.Core.Misbinding 10357590007603836840

MojoGrimoire.Core.misboundCallee 4673646343404971791

MojoGrimoire.Core.misbinding? 18361468916938695017

MojoGrimoire.Core.viaMethod 5686676972107286868

MojoGrimoire.Core.viaParts 246478136392236064

MojoGrimoire.Core.boundCallee 371330478716639487

MojoGrimoire.Core.boundName? 18195396023309003390

MojoGrimoire.Core.indicesCall 1433267028508205265

MojoGrimoire.Core.indices 16775981835087571081

MojoGrimoire.Core.indices? 7630462474147011836

MojoGrimoire.Core.indexOf 13783702731917771116

MojoGrimoire.Core.givenPrefix 14801060496208980626

MojoGrimoire.Core.givenCallee 7147990281097939407

MojoGrimoire.Core.givenNames 15670333150891055908

MojoGrimoire.Core.placeKeyword 8515463188535490651

MojoGrimoire.Core.placeMark 6271114651939441478

MojoGrimoire.Core.placeOf 5555916936787361259

MojoGrimoire.Core.spotMark 4545263972610004552

MojoGrimoire.Core.hiddenLocation 2384215400850606764

MojoGrimoire.Core.boundIndicesCall 14473199864587104670

MojoGrimoire.Core.inBrackets 13436240247622381106

MojoGrimoire.Core.isBoundIndices 17008269402768433745

MojoGrimoire.Core.severalIndices 4073083749230255324

MojoGrimoire.Core.metView 13695216901867649115

MojoGrimoire.Core.metParts? 6460107184470572869

```
