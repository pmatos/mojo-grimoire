import VersoManual
import MojoGrimoire.Parse.ListedParts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.ListedParts` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The parts of an entry with an operator: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.listedParts MojoGrimoire.Parse.listedParts.named
*Definition: the parts of an entry.* The operands are names, members of names, types with
their arguments and literals. A constant whose value is a literal stands for that. `and` and `or`
test each operand by itself.
:::

:::readable MojoGrimoire.Parse.joinsNoTraits
*Definition: an entry that is no composition.* An operator other than `&`, a member, or an operand that
is no trait makes an entry an expression.
:::

```pins

MojoGrimoire.Parse.listedParts 10442875710428670647

MojoGrimoire.Parse.listedParts.named 5949860513399719192

MojoGrimoire.Parse.joinsNoTraits 16386493747931596455
```
