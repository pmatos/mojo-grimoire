import VersoManual
import MojoGrimoire.Parse.HiddenTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.HiddenTypes`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Types that a variable hides: readable blocks" =>

:::moduleDocs (fingerprint := "4752620394563211960")
:::

Types whose name a variable hides.

Inside its scope, a variable or a parameter hides a type of its name, as
it hides a function in a call (#176), so the compiler rejects the name in
a type: "cannot use a dynamic value in type specification" for a whole
type, and "cannot use a dynamic value in a parameter list" inside
`List[…]` or `Array[…]`, as the pinned nightly 1.3.0.dev2026111905 does.
The hidden name is `Int`, `Bool`, a struct of the program, or any other
name, which no struct declares. This pass marks each such name with
`hiddenTy` in the types that the program writes, before `Self` is
resolved and before inference, which writes types that the program does
not, and the checker rejects the mark as `valueAsType` (#193).

A parameter hides the types of the parameters after it and the
function's result, and a variable declared with `var` or bound with `ref`
the types after its declaration in its block, not its own. A field hides
nothing. `List` and `Array` themselves are not marked: a variable of that
name makes `List[…]` a subscript of the variable, which the compiler
reports otherwise. Nor are `None`, which no variable may be named, and
`Self`.

:::readable MojoGrimoire.Parse.Ty.markHidden (fingerprint := "2266457470116632289")
*Definition: marking a type.* Where the variables $`vs` are in scope, a
type $`\mathsf{Int}`, $`\mathsf{Bool}` or a struct $`S` other than
`Self`, also inside a list or an array type, is marked as hidden
(`hiddenTy`) when one of $`vs` has its name. `List`, `Array` and `None`
are never marked.
:::

:::readable MojoGrimoire.Parse.Place.markHidden MojoGrimoire.Parse.Expr.markHidden MojoGrimoire.Parse.Expr.listMarkHidden (fingerprint := "16868986933925804747")
*Definition: marking an expression.* The types of
$`\mathsf{List}[u]()` and $`\mathsf{List}[u](\ldots)` are marked wherever
they stand in an expression, also inside an index of a place. A literal's
type, which inference finds, is left as it is.
:::

:::readable MojoGrimoire.Parse.Stmt.markHidden MojoGrimoire.Parse.Stmt.blockMarkHidden (fingerprint := "3862229482203691464")
*Definition: marking a block.* A statement's types and expressions are
marked where the variables before it are in scope. $`\mathsf{var}~x : t`
marks $`t` and its initializer without $`x`, then brings $`x` into scope,
as $`\mathsf{ref}~x = e` does; the blocks of `if` and `while` mark their
statements in a scope that ends with them.
:::

:::readable MojoGrimoire.Parse.Param.listMarkHidden MojoGrimoire.Parse.FunDecl.markHidden MojoGrimoire.Parse.markHidden (fingerprint := "8523725994213723901")
*Definition: marking a program.* Each parameter's type is marked where
the parameters before it are in scope, and the result and the body where
every parameter is. A program's functions, and its structs' methods,
initializers and destructors, are marked; a field's type is not, since no
variable is in scope there. The initializers a struct declares before its last (`replacedInits`) are left as parsed: nothing runs them.
:::
