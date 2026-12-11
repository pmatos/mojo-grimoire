import VersoManual
import MojoGrimoire.Check.StmtEquations
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.StmtEquations` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Statement equations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.checkSimple_decl
*Rule: declarations.* A declaration of any variable but `_` is checked
as a declaration: its type and initializer, then its slot.
:::

:::readable MojoGrimoire.Check.checkSimple_expr MojoGrimoire.Check.checkSimple_expr_place MojoGrimoire.Check.checkSimple_expr_transfer MojoGrimoire.Check.checkSimple_plainExpr
*Rule: expression statements.* An expression on a line of its own must have a type. A call also follows the rules for subscript setters and may return a reference only if it does not point into a temporary. A call whose result origin names a `var` parameter is checked by reference because a standalone statement does not read the result. A place on a line of its own is typed and, through the elements and $`q\,\hat{}` it goes through, located; it is neither copied nor moved, so a bare variable or a field of one may be empty, while an element and $`q\,\hat{}` need the value each reads. $`p\,\hat{}` there is checked as a transfer, with the value it would give up, but moves nothing. An integer or Boolean literal, or an operator expression, only needs its expression validated.
:::

```pins
MojoGrimoire.Check.checkSimple_decl 9848527759247914906

MojoGrimoire.Check.checkSimple_expr 16087483452496275460

MojoGrimoire.Check.checkSimple_expr_place 16217199582616372225

MojoGrimoire.Check.checkSimple_expr_transfer 1357806951873319328

MojoGrimoire.Check.checkSimple_plainExpr 3241196224494836560
```
