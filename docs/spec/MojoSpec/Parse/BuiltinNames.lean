import VersoManual
import MojoGrimoire.Parse.BuiltinNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.BuiltinNames` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Builtin names that a struct takes: readable blocks" =>

:::moduleDocs
:::

The names of the builtin types that a struct of a program takes.

A struct named `Int`, `Bool` or `String` shadows the builtin type of that name in
every type of the program, wherever it stands, before the struct's own
declaration too. The corresponding name in a parameter, a result, a field or a
variable is the struct, and so is the element type of a `List[…]` or an
`Array[…]`. No declaration binds the name `None`, so no struct takes it, and
`NoneType` is a type of the program from the start. A literal keeps the
builtin type, which a struct named `Int` or `Bool` does not take: `5` is
an `IntLiteral` and `True` is a `Bool`, so an `IntLiteral` initializes no
variable of the struct's type. A `List[…]` or an `Array[…]` whose name a
struct of the program takes is outside the subset, since the struct takes
no type arguments.

A program's struct of a builtin type's name is bound before `Self` is
resolved and before inference writes the types that the program does not.

:::readable MojoGrimoire.Parse.declaresStruct MojoGrimoire.Parse.Ty.bindBuiltin MojoGrimoire.Parse.FnParams.bindBuiltin
*Definition: binding a type.* The program declares a struct named $`n`
(`declaresStruct`) when one of its struct declarations has that name. A
type of a name `Int`, `Int8` or another number type, `Bool` or `String` is
the struct when the program declares one of that name, and the builtin type
otherwise, with `Byte` another name of `UInt8` and `StringSlice` another
name of `StringSpan`, and so are `Never` and `NoneType`, also
as the element type of a list, an array or a view, as the target of a pointer, and as a parameter's type or
the result of a function type, which are bound in the same way. `None` and the other types are left as they are.
:::

:::readable MojoGrimoire.Parse.Place.bindBuiltin MojoGrimoire.Parse.Expr.bindBuiltin MojoGrimoire.Parse.Expr.listBindBuiltin
*Definition: binding an expression.* A place and an expression are bound
wherever a type stands in them: in an index of a place, and in the
element type of $`\mathsf{List}[T](\ldots)`. A literal's type is
inference's and is not bound.
:::

:::readable MojoGrimoire.Parse.Stmt.bindBuiltin MojoGrimoire.Parse.Stmt.blockBindBuiltin
*Definition: binding a block.* A statement's types and expressions are
bound, and those of the statements it holds.
:::

:::readable MojoGrimoire.Parse.lateNames MojoGrimoire.Parse.FunDecl.hidesLate MojoGrimoire.Parse.FunDecl.bindBuiltin
*Rule: names that a variable hides.* `Byte`, `Codepoint`, `NoneType`,
`StaticString` and `StringSlice` stay names in a function that has a parameter or
a variable of that name, as the name of a struct does. The types after the variable
are then hidden by it, and the name is the builtin type elsewhere.
:::

:::readable MojoGrimoire.Parse.FunDecl.bindNames MojoGrimoire.Parse.StructDecl.bindBuiltin MojoGrimoire.Parse.bindBuiltinNames
*Definition: binding a program.* Each function's parameter, result, error and
body types are bound; the field types of each struct, its initializers, its
destructor's and its methods' types too. A whole program is bound before
`Self` is resolved.
:::

```pins
MojoGrimoire.Parse.declaresStruct 13236940521970835563

MojoGrimoire.Parse.Ty.bindBuiltin 5267589714065901212

MojoGrimoire.Parse.Place.bindBuiltin 14392350113387909633

MojoGrimoire.Parse.Expr.bindBuiltin 8867784144879342263

MojoGrimoire.Parse.Expr.listBindBuiltin 5579407658215419373

MojoGrimoire.Parse.Stmt.bindBuiltin 7477810457156924894

MojoGrimoire.Parse.Stmt.blockBindBuiltin 4820738976500536047

MojoGrimoire.Parse.FunDecl.bindBuiltin 8910411108562559128

MojoGrimoire.Parse.StructDecl.bindBuiltin 2057038629020376703

MojoGrimoire.Parse.bindBuiltinNames 8704590078849616201

MojoGrimoire.Parse.FnParams.bindBuiltin 5082136475935463040

MojoGrimoire.Parse.lateNames 7078599883747281463

MojoGrimoire.Parse.FunDecl.hidesLate 5686610691100811281

MojoGrimoire.Parse.FunDecl.bindNames 17322895513106232772
```
