import VersoManual
import MojoGrimoire.Parse.HiddenTypes
import MojoGrimoire.Parse.Expr
import MojoGrimoire.Check.ValueCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.HiddenTypes`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Types that a variable hides: readable blocks" =>

:::moduleDocs
:::

Types whose name a variable hides.

Inside its scope, a variable or a parameter hides a type of its name, as
it hides a function in a call, so the name is invalid in a type: "cannot
use a dynamic value in type specification" for a whole type, and "cannot
use a dynamic value in a parameter list" inside `List[…]` or `Array[…]`.
The hidden name is `Int`, `Bool`, a struct of the program, or any other
name, which no struct declares. Each such name is marked with
`hiddenTy` in the types that the program writes, before `Self` is
resolved and before inference, which writes types that the program does
not, and validation rejects the mark as `valueAsType`.

A parameter hides the types of the parameters after it and the
function's result, and a variable declared with `var` or bound with `ref`
the types after its declaration in its block, not its own. A field hides
nothing. A variable named `List` or `Array` makes the brackets a
subscript. Its meaning depends on the receiver's type.

:::readable MojoGrimoire.Parse.TyEnv.sourceVar MojoGrimoire.Parse.TyEnv.collectionIndex MojoGrimoire.Parse.TyEnv.collectionType MojoGrimoire.Parse.TyEnv.collectionParams MojoGrimoire.Parse.FunDecl.collectionTypes MojoGrimoire.Parse.TyEnv.collectionUse (pin := MojoGrimoire.Check.hiddenTypeError) (pin := MojoGrimoire.Check.checkValueCall) (pin := MojoGrimoire.Parse.TyEnv.indexResult) (pin := MojoGrimoire.Check.bindsSourceName) (pin := MojoGrimoire.Parse.declaredMethod) (pin := MojoGrimoire.Parse.otherParam) (pin := MojoGrimoire.Parse.collectionApplication)
*Definition: collections and subscripts.* In a written collection type,
the innermost declaration of `List` or `Array` in scope determines the
meaning of the name. For each parameter this includes the parameters
before it, and for the result, all parameters. The same rule applies
inside each function type, in its own scope. A local `ref` binding
in an annotation is itself a dynamic value. Otherwise a variable
receives the subscript. Within an expression a subscript's index
is itself an expression, even where an ordinary collection name would
take a type. A missing getter comes before an unknown index,
and an unknown index before a call that does not fit. An integer
or range variable indexed by a type rejects the type as an index. Indexed by
an integer it gives a value, which cannot serve as a type. Calling
that value, as in `List[i]()`, gives `missingMethod` once the call's
arguments are typed. In the expression `Array[List[i], 1]` with
`Array` bound to a range, an inner subscript on another range or
a struct with a declared getter gives the first index. The inner
argument must first fit that getter's index parameter. For example,
a getter that requires a `Bool` accepts a Boolean variable there and
rejects an integer. When the inner call fits, the outer getter has too
many arguments. In a type annotation,
a value used as a type still gives `valueAsType`. A list or array has no
overload for an index that is a type. The error stays at the position
of the written type, even inside another type (`hiddenTypeError`).
:::

:::readable MojoGrimoire.Parse.Ty.markHidden MojoGrimoire.Parse.FnParams.markHidden
*Definition: marking a type.* Where the variables $`vs` are in scope, a
type $`\mathsf{Int}`, $`\mathsf{Bool}` or a struct $`S` other than
`Self`, also inside a list, an array or a function type, is marked as hidden
(`hiddenTy`) when one of $`vs` has its name. This leaves `List` and
`Array` to `collectionType` and leaves `None` alone. Each named parameter
of a function type enters scope after its own type. It hides the name
in later parameter types and the result, including in their nested types.
The scope ends with the function type.
:::

:::readable MojoGrimoire.Parse.Place.markHidden MojoGrimoire.Parse.Expr.markHidden MojoGrimoire.Parse.Expr.listMarkHidden
*Definition: marking an expression.* The types of
$`\mathsf{List}[u]()` and $`\mathsf{List}[u](\ldots)` are marked wherever
they stand in an expression, also inside an index of a place. A literal's
type, which inference finds, is left as it is.
:::

:::readable MojoGrimoire.Parse.Stmt.markHidden MojoGrimoire.Parse.Stmt.blockMarkHidden
*Definition: marking a block.* A statement's types and expressions are
marked where the variables before it are in scope. $`\mathsf{var}~x : t`
marks $`t` and its initializer without $`x`, then brings $`x` into scope,
as $`\mathsf{ref}~x = e` does, unless $`x` is $`\_`, which a typed discard
leaves out of scope; the blocks of `if` and `while` mark their
statements in a scope that ends with them.
:::

:::readable MojoGrimoire.Parse.Param.listMarkHidden MojoGrimoire.Parse.FunDecl.markHidden MojoGrimoire.Parse.markHidden
*Definition: marking a program.* Each parameter's type is marked where
the parameters before it are in scope, and the result and the body where
every parameter is. The rule applies to functions, methods, destructors
and initializers, including ones replaced by a later initializer. A
field starts with no variables in scope. Function types in its type
can still bind names, including `List` and `Array`.
:::

```pins
MojoGrimoire.Parse.Ty.markHidden 16949611227334568968

MojoGrimoire.Parse.Place.markHidden 8892787930051238261

MojoGrimoire.Parse.Expr.markHidden 297087928872584793

MojoGrimoire.Parse.Expr.listMarkHidden 3216379545105854990

MojoGrimoire.Parse.Stmt.markHidden 17831554687500743094

MojoGrimoire.Parse.Stmt.blockMarkHidden 14777377635649095953

MojoGrimoire.Parse.Param.listMarkHidden 10092005406178970791

MojoGrimoire.Parse.FunDecl.markHidden 16185765374087766176

MojoGrimoire.Parse.markHidden 1957675251531452120

MojoGrimoire.Parse.TyEnv.sourceVar 9371032818588532443

MojoGrimoire.Parse.TyEnv.collectionIndex 15334865755082939207

MojoGrimoire.Parse.TyEnv.collectionType 13862246631360592712

MojoGrimoire.Parse.TyEnv.collectionParams 973509194842494639

MojoGrimoire.Parse.FunDecl.collectionTypes 18273198825655872594

MojoGrimoire.Parse.FnParams.markHidden 14018898468835371637

MojoGrimoire.Check.hiddenTypeError 6453157285409365078

MojoGrimoire.Check.checkValueCall 2373118811660692112

MojoGrimoire.Parse.TyEnv.indexResult 17136901017830781625

MojoGrimoire.Check.bindsSourceName 13531871300622531402

MojoGrimoire.Parse.declaredMethod 8167934019846238743

MojoGrimoire.Parse.TyEnv.collectionUse 4719168262463030639

MojoGrimoire.Parse.otherParam 18242401186287125925

MojoGrimoire.Parse.collectionApplication 2146814262453836462
```
