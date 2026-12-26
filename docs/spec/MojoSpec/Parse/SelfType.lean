import VersoManual
import MojoGrimoire.Parse.SelfType
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.SelfType`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Self in fields and methods: readable blocks" =>

:::moduleDocs
:::

`Self` in the fields and methods of a struct.

Inside a struct's methods, its initializers and its destructor, the type
`Self` is the struct itself: in the types of parameters and results, of
the variables declared and of the literals `List[Self]()` and
`List[Self](…)`, and `Self(…)` constructs the struct. `Self` reads as
the name of a struct, which is replaced by the struct before inference,
also as the receiver of a call of a method through the struct's name,
$`\mathtt{Self}.m(\ldots)`, which calls the method of the struct.
Every operator method that takes another value of its struct needs
`Self` as a parameter type. Outside a struct the type `Self` has no
declaration and gives `unknownVariable`.

:::readable MojoGrimoire.Parse.Ty.withSelf MojoGrimoire.Parse.FnParams.withSelf MojoGrimoire.Parse.Place.withSelf MojoGrimoire.Parse.Expr.withSelf MojoGrimoire.Parse.Expr.listWithSelf MojoGrimoire.Parse.Stmt.withSelf MojoGrimoire.Parse.Stmt.blockWithSelf (pin := MojoGrimoire.Parse.indexWithSelf)
*Definition: replacing Self.* `Self` is replaced by the struct $`S` in a
type, also inside a list, an array or a function type, and in every type that a
place, an expression or a statement holds: the type of a declared
variable, of a list literal, of $`\mathsf{List}[u](\ldots)` and of a call
of a value. It is
also the struct's name as the receiver of a method call written through
it, $`\mathtt{Self}.m(\ldots)`, which calls the method of the struct, and as a value:
`print(Self)`, `Self.x` and `Self = 1` have the errors that $`S` has there.
In an index inside a type, `Self` continues to mean $`S` even if a
local variable named $`S` is in scope. This applies to `(Self)` and
to operands of an arithmetic expression. A name such as `Selfish`
has its own binding.
:::

:::readable MojoGrimoire.Parse.StructDecl.withSelfFields
*Definition: Self in a field.* In a struct `Node`, the type `Self` means
`Node` at any nesting depth. A field of type `Self` or `Array[Self, 2]`
would contain the struct by value and gives `recursiveStruct`. A field of
type `List[Self]` can hold children of type `Node`, since the list has a
fixed size.
:::

:::readable MojoGrimoire.Parse.FunDecl.withSelfSignature MojoGrimoire.Parse.FunDecl.withSelf MojoGrimoire.Parse.resolveSelf
*Definition: Self in a program.* In each struct's methods, initializers,
destructor and destructor declarations, `Self` is the struct: in the
types of their parameters, results and errors, and inside their bodies. The
same substitution applies to each field of the struct. If a field
type in `Box` uses a getter of `U`, the getter's result `Self` denotes
`U`. Free functions keep `Self` as written.
:::

```pins
MojoGrimoire.Parse.Ty.withSelf 2695557693954721715

MojoGrimoire.Parse.Place.withSelf 11864882129738444823

MojoGrimoire.Parse.Expr.withSelf 13430248385884861698

MojoGrimoire.Parse.Expr.listWithSelf 2319002514083281973

MojoGrimoire.Parse.Stmt.withSelf 2579066361036017883

MojoGrimoire.Parse.Stmt.blockWithSelf 111376009153762654

MojoGrimoire.Parse.FunDecl.withSelf 11323606535337360163

MojoGrimoire.Parse.resolveSelf 4293030817348818199

MojoGrimoire.Parse.StructDecl.withSelfFields 2991062861569065401

MojoGrimoire.Parse.FnParams.withSelf 14916172399001312213

MojoGrimoire.Parse.indexWithSelf 17945998974165624089

MojoGrimoire.Parse.FunDecl.withSelfSignature 10378557691941814302
```
