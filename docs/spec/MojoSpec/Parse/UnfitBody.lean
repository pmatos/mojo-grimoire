import VersoManual
import MojoGrimoire.Parse.UnfitBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.UnfitBody`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Bodies that do not fit their decorators: readable blocks" =>

:::moduleDocs
:::

Two decorators say what the body of their function may be.

:::readable MojoGrimoire.Parse.beyondExpr MojoGrimoire.Parse.beyondBody MojoGrimoire.Parse.markUnfit
*Rule: bodies that do not fit.* The body of an `@unavailable` function is `...`, after
a docstring or alone. That of a function with `@always_inline("builtin")` has, up to its
first `return`, no `if`, no loop, no augmented assignment and no literal of a
$`\mathsf{Float64}`. The mark `unfitBody` stands among the decorators of a function that
breaks this rule. Its error comes with the checks of the decorators and of the body.
:::

```pins
MojoGrimoire.Parse.beyondExpr 6331792235519575312

MojoGrimoire.Parse.beyondBody 16182828884942226759

MojoGrimoire.Parse.markUnfit 12572621817341725084
```
