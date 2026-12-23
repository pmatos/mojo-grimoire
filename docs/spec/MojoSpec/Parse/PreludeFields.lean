import VersoManual
import MojoGrimoire.Parse.PreludeFields
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.PreludeFields` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Fields of the type List: readable blocks" =>

:::moduleDocs
:::

Fields of the type `List`.

Where no variable named `List` is in scope, and the program declares no
struct and no function of that name, `List.a` is a field of the type
`List`. A variable named `List` hides the type from its declaration to the
end of its block, and a parameter named `List` in the whole body.

:::readable MojoGrimoire.Parse.Place.markListFields MojoGrimoire.Parse.Expr.markListFields MojoGrimoire.Parse.Expr.listMarkListFields
*Definition: fields in an expression.* In each place and expression, the
name `List` of a field $`\mathsf{List}.a`, and of a method call
$`\mathsf{List}.a(\ldots)`, is replaced by the root of the field $`a` of
`List`.
:::

:::readable MojoGrimoire.Parse.Stmt.markListFields MojoGrimoire.Parse.Stmt.blockMarkListFields
*Definition: fields in a block.* The fields are replaced in each statement
of a block up to a declaration of a variable named `List`, whose initial
value still sees the type. The blocks of `if`, `else` and `while` are
scopes of their own.
:::

:::readable MojoGrimoire.Parse.FunDecl.markListFields MojoGrimoire.Parse.markPreludeFields
*Definition: fields in a program.* The fields are replaced in the body of
each function, method and initializer that has no parameter named `List`,
and in each destructor. A program that declares a struct or a function
named `List` is left as written.
:::

```pins
MojoGrimoire.Parse.Place.markListFields 11964346706141786310

MojoGrimoire.Parse.Expr.markListFields 10193255715776923696

MojoGrimoire.Parse.Expr.listMarkListFields 16822406547044060120

MojoGrimoire.Parse.Stmt.markListFields 1498145586553028158

MojoGrimoire.Parse.Stmt.blockMarkListFields 3398091681268139845

MojoGrimoire.Parse.FunDecl.markListFields 3636074929310129703

MojoGrimoire.Parse.markPreludeFields 6173194779053603002
```
