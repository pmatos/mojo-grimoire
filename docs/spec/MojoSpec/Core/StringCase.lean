import VersoManual
import MojoGrimoire.Core.StringCase
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "String case conversion" =>

:::moduleDocs
:::

Case conversion can expand one Unicode scalar into a sequence of two
or three scalars.

:::readable MojoGrimoire.Core.CaseMapping MojoGrimoire.Core.CaseMapping.first MojoGrimoire.Core.CaseMapping.last
*Case mappings.* A mapping replaces one scalar by a string, or gives a
run of pairs. A run starts at its first source scalar and continues by
steps of one or two through its last source scalar, inclusive. The
corresponding results start at the target and advance by the same step.
With a step of two, the scalars between successive sources are unchanged.
A single replacement has the same first and last source scalar.
:::

:::readable MojoGrimoire.Core.uppercaseMappings MojoGrimoire.Core.lowercaseMappings
*Uppercase and lowercase forms.* Each direction has its own mappings
outside ASCII. For example, the uppercase form of `ß` is `SS`, while
the lowercase form of `ẞ` is `ß`. The lowercase form of `İ` consists
of `i` followed by the combining dot above, `U+0307`.
:::

:::readable MojoGrimoire.Core.convertCase MojoGrimoire.Core.stringUpper MojoGrimoire.Core.stringLower
*Changing case.* For a string `s`, `s.upper()` uses the uppercase
mapping of each scalar, and `s.lower()` uses the lowercase mapping.
Within ASCII, the letters `a` through `z` pair with `A`
through `Z` in order. A scalar with no mapping in the chosen direction
is unchanged. The result concatenates the forms in source order.
Surrounding scalars do not affect the choice. Thus `ΟΣ` becomes `οσ`
in lowercase, even though `Σ` ends the word.
:::

```pins
MojoGrimoire.Core.CaseMapping 3865511858981175031

MojoGrimoire.Core.CaseMapping.first 5912841832398918028

MojoGrimoire.Core.CaseMapping.last 3024367433387894818

MojoGrimoire.Core.uppercaseMappings 2114157762031213583

MojoGrimoire.Core.lowercaseMappings 17522886238094519163

MojoGrimoire.Core.convertCase 3632722749270306633

MojoGrimoire.Core.stringUpper 13762860404100406425

MojoGrimoire.Core.stringLower 12995069881913597477
```
