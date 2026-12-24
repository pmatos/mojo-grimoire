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
*Rule: expression statements.* An expression on a line of its own must
have a type. A call also follows the rules for subscript setters. It
cannot return a reference through a binding to a borrowed temporary
here. A result whose origin names a `var` parameter may point into a
temporary consumed by the call because the statement leaves it unread.
The call's result ends there, so it must be one that may be destroyed
(`requireDeinitable`).

A place on a line of its own is typed and located. The statement leaves
its value in place without copying it. A bare variable or a field of one
may be empty. An element and $`q\,\hat{}` need the value each reads.
A transfer $`p\,\hat{}` on its own must be possible, though the statement
moves nothing; one of a field of what a call gives always is
(`fieldOfValue`). An integer or Boolean literal, or an operator expression,
only needs its expression validated.
:::

```pins
MojoGrimoire.Check.checkSimple_decl 9848527759247914906

MojoGrimoire.Check.checkSimple_expr 16043093730371272729

MojoGrimoire.Check.checkSimple_expr_place 16217199582616372225

MojoGrimoire.Check.checkSimple_expr_transfer 5566670626941561612

MojoGrimoire.Check.checkSimple_plainExpr 2876314405549109247
```
