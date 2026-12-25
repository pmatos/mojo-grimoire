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
The hidden name is `Int`, `Bool`, `String`, a struct of the program, or any other
name, which no struct declares. Each such name is marked with
`hiddenTy` in the types that the program writes, before `Self` is
resolved and before inference, which writes types that the program does
not, and validation rejects the mark as `valueAsType`.

A parameter hides the types of the parameters after it and the
function's result, and a variable declared with `var` or bound with `ref`
the types after its declaration in its block, not its own. A field hides
nothing. A variable named `List` or `Array` makes the brackets a
subscript. Its meaning depends on the receiver's type.

:::readable MojoGrimoire.Parse.CollectionLookup MojoGrimoire.Parse.FunDecl.lookupCollections MojoGrimoire.Parse.TyEnv.collectionParam MojoGrimoire.Parse.TyEnv.collectionIndex MojoGrimoire.Parse.TyEnv.collectionType MojoGrimoire.Parse.TyEnv.collectionParams MojoGrimoire.Parse.FunDecl.collectionTypes MojoGrimoire.Parse.TyEnv.collectionUse (pin := MojoGrimoire.Check.hiddenTypeError) (pin := MojoGrimoire.Check.indexErrorType) (pin := MojoGrimoire.Check.checkValueCall) (pin := MojoGrimoire.Parse.TyEnv.indexResult) (pin := MojoGrimoire.Parse.TyEnv.sourceVar) (pin := MojoGrimoire.Parse.TyEnv.indexMethod) (pin := MojoGrimoire.Parse.TyEnv.indexOperand) (pin := MojoGrimoire.Check.methodResolution) (pin := MojoGrimoire.Parse.writtenIndex) (pin := MojoGrimoire.Parse.declaredMethod) (pin := MojoGrimoire.Check.funSig) (pin := MojoGrimoire.Parse.collectionApplication)
*Definition: collections and subscripts.* In a written collection type,
the innermost declaration of `List` or `Array` in scope determines the
meaning of the name. For each parameter this includes the parameters
before it, and for the result, all parameters. The same rule applies
inside each function type, in its own scope. A local `ref` binding
in an annotation is itself a dynamic value. A parameter in an inner
function type hides that binding, so the parameter's own type then
determines which index it accepts. A read or `ref` parameter cannot
be changed, even if the outer binding can. Within an expression the index
is itself an expression, even where an ordinary collection name would
take a type. A missing getter takes precedence over errors in its
index. Errors in the index precede a call that does not fit. An integer
or range variable indexed by a type rejects the type as an index. Indexed by
an integer it gives a value, which cannot serve as a type. Calling
that value, as in `List[i]()`, gives `missingMethod` once the call's
arguments are typed. In the expression `Array[List[i], 1]` with
`Array` bound to a range, an inner subscript on another range or
a struct with a declared getter gives the first index. The inner
argument must first fit that getter's index parameter. An `out`
parameter supplies the result and takes no argument. For example,
a getter that requires a `Bool` accepts a Boolean variable there and
rejects an integer. When the inner call fits, the outer getter has too
many arguments.

In a type annotation, the same successful inner getter gives
`valueAsType`. This holds for literal indices as well. If `List` is a
range, `Array[List[1], 1]` in a type position uses the integer result
as a type. With an integer or range named `Array`, a computed index
that depends on a variable, as in `Array[i + 1, 1]`, is itself dynamic
and gives `valueAsType`. The same rule applies before converting
the argument of `List[i + 1]` to the type of the getter’s parameter.
A plain name or a constant expression such as `1 + 2 * 3` reaches
the getter’s conversion or arity check. A list or array has no
overload for an index that is a type. With a String named `List`,
`List[i]` and `List[1 + 1]` give `ambiguousStringIndex`. With a String
named `List` or `Array`, a type or Boolean index, or two indices,
fit no getter. The error stays at the position
of the written type, even inside another type (`hiddenTypeError`).
:::

:::readable MojoGrimoire.Parse.Ty.markHidden MojoGrimoire.Parse.FnParams.markHidden
*Definition: marking a type.* Where the variables $`vs` are in scope, a
number type, $`\mathsf{Bool}`, `String` or a struct $`S` other than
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
statements in a scope that ends with them. Where a variable hides the struct $`X`,
`except X:` names the error $`X`.
:::

:::readable MojoGrimoire.Parse.TyEnv.signatureType MojoGrimoire.Parse.StructDecl.signatureTypes MojoGrimoire.Parse.StructDecl.collectionTypes MojoGrimoire.Parse.resolveCollections (pin := MojoGrimoire.Check.methodResolution) (pin := MojoGrimoire.Parse.FunDecl.withSelfSignature) (pin := MojoGrimoire.Check.badParamOrder)
*Member types.* A member's type can depend on the signatures of
other members. For example, a subscript in the type of a field can
require a getter whose result type itself contains a subscript. An
operand such as `1` in the latter signature supplies an index. It
cannot name a type in the field's declaration. If a function type in
a signature has an unnamed parameter after a named one, its written
type is already invalid before resolving any subscript in it.

Follow the signatures in turn. Each member keeps its own parameters
and its own meaning of `Self`. In a finite chain, the order of the
declarations does not affect the types reached by these lookups. A
missing getter or an invalid type in the last signature is still an
error at the first lookup. Method bodies play no part in this rule.
:::

:::readable MojoGrimoire.Parse.Param.listMarkHidden MojoGrimoire.Parse.FunDecl.markHidden MojoGrimoire.Parse.FunDecl.markNames MojoGrimoire.Parse.markHidden (pin := MojoGrimoire.Parse.Ty.withSelf) (pin := MojoGrimoire.Parse.FunDecl.withSelfSignature)
*Definition: marking a program.* Each parameter's type is marked where
the parameters before it are in scope, and the result and the body where
every parameter is. The other names of builtin types that a variable of the
function hides are bound then (`lateNames`). The rule applies to functions, methods, destructors
and initializers, including ones replaced by a later initializer. A
field starts with no variables in scope. Function types in its type
can still bind names, including `List` and `Array`. In such a type
`Self` denotes the enclosing struct, including when a subscript
checks the type of an index.
:::

```pins
MojoGrimoire.Parse.Ty.markHidden 9573775382989761409

MojoGrimoire.Parse.Place.markHidden 5735979941035704234

MojoGrimoire.Parse.Expr.markHidden 8575278182578788706

MojoGrimoire.Parse.Expr.listMarkHidden 47336843336420103

MojoGrimoire.Parse.Stmt.markHidden 13319541261592240016

MojoGrimoire.Parse.Stmt.blockMarkHidden 11824172565085248463

MojoGrimoire.Parse.Param.listMarkHidden 11844495401430438614

MojoGrimoire.Parse.FunDecl.markHidden 8396998234201622228

MojoGrimoire.Parse.markHidden 14757168291503332033

MojoGrimoire.Parse.TyEnv.sourceVar 12846938516006676828

MojoGrimoire.Parse.TyEnv.collectionIndex 5820417421014299265

MojoGrimoire.Parse.TyEnv.collectionType 16432851208522736244

MojoGrimoire.Parse.TyEnv.collectionParams 16573747979661998349

MojoGrimoire.Parse.FunDecl.collectionTypes 1396795604736013775

MojoGrimoire.Parse.FnParams.markHidden 5993336193864856924

MojoGrimoire.Check.hiddenTypeError 14390621729370783018

MojoGrimoire.Check.checkValueCall 5208520488178307264

MojoGrimoire.Parse.TyEnv.indexResult 11534152169394748331

MojoGrimoire.Parse.declaredMethod 930830783264592162

MojoGrimoire.Parse.TyEnv.collectionUse 15670677459773245654

MojoGrimoire.Parse.collectionApplication 5420443197802540458

MojoGrimoire.Parse.CollectionLookup 6427589514313053632

MojoGrimoire.Parse.FunDecl.lookupCollections 5657535250831990444

MojoGrimoire.Parse.TyEnv.collectionParam 12988524074036071701

MojoGrimoire.Check.indexErrorType 11017402335989670639

MojoGrimoire.Parse.TyEnv.indexMethod 16904374757871437012

MojoGrimoire.Parse.TyEnv.indexOperand 6211418399831669260

MojoGrimoire.Check.methodResolution 8386552603133521402

MojoGrimoire.Parse.writtenIndex 7442698545506470241

MojoGrimoire.Check.funSig 11591130746016848215

MojoGrimoire.Parse.TyEnv.signatureType 15792628459163442886

MojoGrimoire.Parse.StructDecl.signatureTypes 10792493216036707751

MojoGrimoire.Parse.StructDecl.collectionTypes 10494071630423166984

MojoGrimoire.Parse.resolveCollections 15544632888403801724

MojoGrimoire.Parse.FunDecl.withSelfSignature 10378557691941814302

MojoGrimoire.Check.badParamOrder 5353927709105295613

MojoGrimoire.Parse.Ty.withSelf 14819159610035077295

MojoGrimoire.Parse.FunDecl.markNames 17981556880048030917
```
