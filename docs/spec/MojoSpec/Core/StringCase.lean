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

MojoGrimoire.Core.CaseMapping.first 17716908620803475844

MojoGrimoire.Core.CaseMapping.last 4905818665752974541

MojoGrimoire.Core.uppercaseMappings 6205622328047483759

MojoGrimoire.Core.lowercaseMappings 15496745599928865847

MojoGrimoire.Core.convertCase 16334089779366060333

MojoGrimoire.Core.stringUpper 12708157678191708262

MojoGrimoire.Core.stringLower 1524135086659761234
```
