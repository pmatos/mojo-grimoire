import VersoManual
import MojoGrimoire.Core.TextTemplate
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "T-strings" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.templateCall MojoGrimoire.Core.isTemplate
*Definition: a t-string.* `t"u₀{e₁}u₁…{eₙ}uₙ"` has $`n + 1` texts and $`n` holes, each
an expression. A text may be empty. T-strings side by side are one.
:::

:::readable MojoGrimoire.Core.templateNumber MojoGrimoire.Core.templatePrefix MojoGrimoire.Core.numberedTemplate MojoGrimoire.Core.templateIndex MojoGrimoire.Core.isTemplateName MojoGrimoire.Core.valueTemplate
*Definition: the type of a t-string.* A t-string is a value of a type `TString`, not
a `String`. No two t-strings of a program have the same type, so each has a number, in the order of
the source: `t = t"{x}"` is a `typeMismatch` even where $`t` was made by the same text.
:::

:::readable MojoGrimoire.Core.isTemplateTy
*Definition: the type of a t-string.* A t-string that another value holds has a type of its
own, `_TString[id, parts]`, which no other t-string has.
:::

:::readable MojoGrimoire.Core.templateTrait MojoGrimoire.Core.templateSourceTrait
*Definition: the name `TString`.* A program that imports it from `std.format.tstring` can write it for
the type of a parameter, `m: TString`, and of a variable, `var m: TString = t"{x}"`. It stands for the type of
any t-string, as `Some[TString]` does for a trait `TString` that every t-string has and no other type.
:::

```pins
MojoGrimoire.Core.isTemplateTy 18389400728986585131

MojoGrimoire.Core.templateCall 4642270820983402196

MojoGrimoire.Core.isTemplate 16337239957853734263

MojoGrimoire.Core.templateNumber 7285925268324161271

MojoGrimoire.Core.templatePrefix 17080175775422551809

MojoGrimoire.Core.numberedTemplate 10214324352237394292

MojoGrimoire.Core.templateIndex 5745103148686583375

MojoGrimoire.Core.isTemplateName 10386436272404024073

MojoGrimoire.Core.valueTemplate 7560760329096803276

MojoGrimoire.Core.templateTrait 13796843626638382521

MojoGrimoire.Core.templateSourceTrait 13567319913356849311
```
