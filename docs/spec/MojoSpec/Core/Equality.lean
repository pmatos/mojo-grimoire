import VersoManual
import MojoGrimoire.Core.Equality
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.Equality`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Equality of terms: readable blocks" =>

:::moduleDocs
:::

Equality of places, expressions and statements, as a test that two terms are the
same tree. Lean's derived equality would be partial on these types, because
they nest lists of themselves, and the build accepts no partial code, so it is written here by structural recursion.

:::readable MojoGrimoire.Core.Place.beq MojoGrimoire.Core.instBEqPlace MojoGrimoire.Core.Expr.beq MojoGrimoire.Core.Place.beqList MojoGrimoire.Core.Expr.beqList MojoGrimoire.Core.Expr.beqOption MojoGrimoire.Core.instBEqExpr
*Definition: equality of places and expressions.* Two places, or two
expressions, are equal when they are the same tree: the same constructor, with equal parts. Lists of
places and of expressions are equal element by element, and optional expressions when both
are absent or both present and equal. This equality is a test, written `==`;
the Lean writes it out by structural recursion, since equality derived by
Lean would be partial on a type that nests lists of itself.
:::

:::readable MojoGrimoire.Core.Stmt.beq MojoGrimoire.Core.Stmt.beqList MojoGrimoire.Core.instBEqStmt
*Definition: equality of statements.* Two statements are equal, written
`==`, when they are the same tree, comparing their expressions with the
equality above and their blocks statement by statement.
:::

:::readable MojoGrimoire.Core.Place.beq_iff MojoGrimoire.Core.Expr.beq_iff MojoGrimoire.Core.Place.beqList_iff MojoGrimoire.Core.Expr.beqList_iff
The code’s Boolean comparisons of places, expressions and their lists return true exactly when the corresponding trees are equal in Lean. In particular, membership tests on destruction targets compare the index expressions embedded in places as well as root names and field paths.
:::

:::readable MojoGrimoire.Core.Expr.beqOption_refl MojoGrimoire.Core.Stmt.beq_refl MojoGrimoire.Core.Stmt.beqList_refl
Every optional expression, statement and block equals itself.
:::

```pins
MojoGrimoire.Core.Place.beq 15150755503484473770

MojoGrimoire.Core.instBEqPlace 10342931291519536645

MojoGrimoire.Core.Expr.beq 1740508357987891805

MojoGrimoire.Core.Place.beqList 11714036563716272382

MojoGrimoire.Core.Expr.beqList 11629596579542879687

MojoGrimoire.Core.Expr.beqOption 4159449219460387487

MojoGrimoire.Core.instBEqExpr 16023486873276755566

MojoGrimoire.Core.Stmt.beq 16476321301058967262

MojoGrimoire.Core.Stmt.beqList 1801905840520237155

MojoGrimoire.Core.instBEqStmt 5653941147251276963

MojoGrimoire.Core.Place.beq_iff 7983404924987348729

MojoGrimoire.Core.Expr.beq_iff 2848800321194784202

MojoGrimoire.Core.Place.beqList_iff 3167734256414613952

MojoGrimoire.Core.Expr.beqList_iff 9948526903133307454

MojoGrimoire.Core.Expr.beqOption_refl 17032441297583644070

MojoGrimoire.Core.Stmt.beq_refl 10563077206738575650

MojoGrimoire.Core.Stmt.beqList_refl 3973394043459664717
```
