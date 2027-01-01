import VersoManual
import MojoGrimoire.Parse.Shadows
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Shadows`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Declarations that shadow a variable: readable blocks" =>

:::moduleDocs
:::

Declarations that shadow a variable of an enclosing block.

A block is a scope. A variable declared with `var` or bound with `ref` in
a nested block of an `if`, an `else`, a `while` or a `for`, may have the
name of a variable or a parameter of an enclosing block. It is a new
variable, which shadows the outer one from its declaration to the end of
its block. Before the declaration, its initializer included, the name is
the outer variable's, so $`\mathsf{var}~x = x + 1` reads the outer $`x`;
after the block it is the outer variable's again. The initializer can
move the outer value, and `ref x = x` can bind another reference to the
same value. Each variable is destroyed after its own last use.

Each such declaration takes a name of its own, and each use in its scope
that name, so that in the later chapters a name denotes one variable in
its scope. A declaration in the block of the variable it repeats, or at
the top of a body with a parameter's name, keeps that variable's name: it
is a redefinition, which validation rejects as `duplicate`.

:::readable MojoGrimoire.Parse.shadowName
*The name of a counter or a shadowing variable.* The $`k`th counter or
shadowing declaration of a body, declared as $`x`, stands under the
name $`x\$\mathtt{shadow}k`, which no program can write, since no name
of a program holds `$`.
:::

:::readable MojoGrimoire.Parse.Scopes MojoGrimoire.Parse.Scopes.find? MojoGrimoire.Parse.Scopes.resolve MojoGrimoire.Parse.Scopes.declare
*Definition: scopes.* The variables in scope are a list of blocks, the
innermost first, each a list of declared names with the names they stand
under. A use of $`x` stands under the name of the innermost variable
$`x` in scope, and under $`x` when none is. Declaring $`x` in the
innermost block keeps the name of a variable $`x` that block already
declares; when only an enclosing block declares one, $`x` takes the next
name $`x\$\mathtt{shadow}k`; otherwise it keeps $`x`. The hidden
variable of each tuple or sequence that a pattern takes apart is a new one.
:::

:::readable MojoGrimoire.Parse.Place.unshadow MojoGrimoire.Parse.Expr.unshadow MojoGrimoire.Parse.Expr.listUnshadow MojoGrimoire.Parse.Scopes.origin MojoGrimoire.Parse.Scopes.originTy MojoGrimoire.Parse.Scopes.originParams
*Definition: renaming an expression.* Each variable of a place or an
expression is renamed to the name it stands under, the callee of a call
too, which names a variable when one in scope hides the function. So is each
variable that an origin in a type names, also inside another type, as in
`Optional[Pointer[Int, origin_of(x)]]`. Fields and methods keep their names.
:::

:::readable MojoGrimoire.Parse.Stmt.unshadow MojoGrimoire.Parse.Stmt.blockUnshadow
*Definition: renaming a block.* A statement is renamed where the
variables declared before it are in scope. $`\mathsf{var}~x : t = e`
renames $`e` before it declares $`x`, as $`\mathsf{ref}~x = e` does, and
$`\mathsf{var}~\_` declares nothing. `print` is a call of the variable
named `print` when one that shadows another is in scope. The body of an initializer
whose new value has a name of its own is renamed in the same way, but its variables
keep their names (`receiverFirst`). The blocks of
`if`, `else` and `while` are renamed in a scope of their own, which ends
with them. Their condition is renamed in the enclosing scope. A
`for` also evaluates its bounds in the enclosing scope. Each counter
gets a name of its own even if it shadows nothing, so a variable of
the same spelling declared after the loop has a separate lifetime.
A `break` or `continue` retains its loop exit.
:::

:::readable MojoGrimoire.Parse.bodyUnshadow MojoGrimoire.Parse.FunDecl.unshadow MojoGrimoire.Parse.unshadow
*Definition: renaming a program.* The top block of a body declares its
parameters, and that of a destructor `self`. A program's functions, and
its structs' methods, initializers and destructors, are renamed.
:::

```pins
MojoGrimoire.Parse.shadowName 6283453529332672899

MojoGrimoire.Parse.Scopes 4737736847147567697

MojoGrimoire.Parse.Scopes.find? 14761417084567470056

MojoGrimoire.Parse.Scopes.resolve 8010973383506837084

MojoGrimoire.Parse.Scopes.declare 10694092317441340522

MojoGrimoire.Parse.Place.unshadow 397290505026681528

MojoGrimoire.Parse.Expr.unshadow 16592561982606381161

MojoGrimoire.Parse.Expr.listUnshadow 17364863388056254886

MojoGrimoire.Parse.Stmt.unshadow 10012636603217803248

MojoGrimoire.Parse.Stmt.blockUnshadow 17821071464568484037

MojoGrimoire.Parse.bodyUnshadow 13743179817009996716

MojoGrimoire.Parse.FunDecl.unshadow 12117507977117786072

MojoGrimoire.Parse.unshadow 14455040863563330925

MojoGrimoire.Parse.Scopes.originTy 15257450616963655165

MojoGrimoire.Parse.Scopes.origin 8943326760710619047

MojoGrimoire.Parse.Scopes.originParams 13837835774185769814

```
