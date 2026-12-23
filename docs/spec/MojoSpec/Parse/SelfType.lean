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
it, $`\mathtt{Self}.m(\ldots)`, which calls the method of the struct.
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
types of their parameters and results, and inside their bodies. The
same substitution applies to each field of the struct. If a field
type in `Box` uses a getter of `U`, the getter's result `Self` denotes
`U`. Free functions keep `Self` as written.
:::

```pins
MojoGrimoire.Parse.Ty.withSelf 18022850074103989544

MojoGrimoire.Parse.Place.withSelf 9347018735249138338

MojoGrimoire.Parse.Expr.withSelf 8775128756299557317

MojoGrimoire.Parse.Expr.listWithSelf 4881502216053505668

MojoGrimoire.Parse.Stmt.withSelf 11980204134700010897

MojoGrimoire.Parse.Stmt.blockWithSelf 2003818576468509597

MojoGrimoire.Parse.FunDecl.withSelf 3181662310316905032

MojoGrimoire.Parse.resolveSelf 15070705560224407003

MojoGrimoire.Parse.StructDecl.withSelfFields 12460125438836545975

MojoGrimoire.Parse.FnParams.withSelf 6344755649490537741

MojoGrimoire.Parse.indexWithSelf 11001649877861588838

MojoGrimoire.Parse.FunDecl.withSelfSignature 522592300948015895
```
