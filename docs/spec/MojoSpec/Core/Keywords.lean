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
`*`. Every parameter after `*` takes an argument by its name alone.
:::

:::readable MojoGrimoire.Core.keywordPrefix MojoGrimoire.Core.keywordArg MojoGrimoire.Core.keywordName? MojoGrimoire.Core.splitKeyword
*Definition: an argument given by keyword.* It is a name and a value. An
argument with no name is positional.
:::

:::readable MojoGrimoire.Core.Misbinding MojoGrimoire.Core.misboundCallee MojoGrimoire.Core.misbinding?
*Definition: why arguments do not bind.* A parameter with no default value has
no argument, a positional argument has no parameter, or a keyword fills none.
:::

:::readable MojoGrimoire.Core.viaMethod MojoGrimoire.Core.viaParts
*Definition: a method called through a type parameter.* The call names the
parameters of the method that the type parameter's bound declares, whatever the
names in the struct that stands for the type parameter.
:::

:::readable MojoGrimoire.Core.boundCallee MojoGrimoire.Core.boundName?
*Definition: a bound call.* A call whose arguments are bound names the one
declaration that it runs, even among overloads, and has an argument for each
parameter.
:::

:::readable MojoGrimoire.Core.indicesCall MojoGrimoire.Core.indices MojoGrimoire.Core.indexOf MojoGrimoire.Core.indices?
*Definition: several indices.* A subscript `s[i, j]`, or one with a keyword,
`s[j=1, i=2]`, holds all its indices as one. `s[i,]` is `s[i]`.
:::

:::readable MojoGrimoire.Core.givenPrefix MojoGrimoire.Core.givenCallee MojoGrimoire.Core.givenNames
*Definition: a call that leaves parameters out.* A function of the library with
parameters that only a keyword reaches is called with the values of those that
the call names, after the others, and with their names.
:::

```pins

MojoGrimoire.Core.Markers 10958678841450048335

MojoGrimoire.Core.Markers.keywordOnly 2328190202706314750

MojoGrimoire.Core.keywordPrefix 6723014321182465159

MojoGrimoire.Core.keywordArg 15817665203144439431

MojoGrimoire.Core.keywordName? 18298197533752443187

MojoGrimoire.Core.splitKeyword 11685108407348524260

MojoGrimoire.Core.Misbinding 6958224889671139559

MojoGrimoire.Core.misboundCallee 6475476535568727307

MojoGrimoire.Core.misbinding? 268514890975231622

MojoGrimoire.Core.viaMethod 15982255697112582321

MojoGrimoire.Core.viaParts 1232749953087770997

MojoGrimoire.Core.boundCallee 9224850042854982556

MojoGrimoire.Core.boundName? 11954170309499579470

MojoGrimoire.Core.indicesCall 5724106500504567563

MojoGrimoire.Core.indices 9688948069384424445

MojoGrimoire.Core.indices? 1241065703086723035

MojoGrimoire.Core.indexOf 15256247591034228639

MojoGrimoire.Core.givenPrefix 2803191517856450113

MojoGrimoire.Core.givenCallee 12113687149620255500

MojoGrimoire.Core.givenNames 9671386676975059844
```
