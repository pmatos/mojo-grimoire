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

:::readable MojoGrimoire.Core.templatePrefix MojoGrimoire.Core.templateName MojoGrimoire.Core.elementTemplate MojoGrimoire.Core.heldTemplate MojoGrimoire.Core.isTemplateName MojoGrimoire.Core.templateParts? MojoGrimoire.Core.isTemplateValue MojoGrimoire.Core.templatePart
*Definition: the type of a t-string.* A t-string is a value of a type `TString`, not
a `String`. The type says what the holes refer to, so no two t-strings have the same
one: `t = t"{x}"` is a `typeMismatch` even where $`t` was made by the same text.
The type of one that a variable holds names its parts, and that of any other says
only that it is a t-string.
:::

```pins

MojoGrimoire.Core.templateCall 4642270820983402196

MojoGrimoire.Core.isTemplate 16337239957853734263

MojoGrimoire.Core.templatePrefix 17080175775422551809

MojoGrimoire.Core.templateName 5911316748883942348

MojoGrimoire.Core.elementTemplate 11212300012649060734

MojoGrimoire.Core.heldTemplate 13805732485471435520

MojoGrimoire.Core.isTemplateName 10386436272404024073

MojoGrimoire.Core.templateParts? 12130540771724244875

MojoGrimoire.Core.isTemplateValue 14385626090380090179

MojoGrimoire.Core.templatePart 11805663909080707465
```
