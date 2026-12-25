import VersoManual
import MojoGrimoire.Core.Source
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Source syntax and explicit ownership" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.Ty.sourceNames MojoGrimoire.Core.FnParams.sourceNames MojoGrimoire.Core.Place.sourceSyntax MojoGrimoire.Core.Expr.sourceSyntax MojoGrimoire.Core.sourceOperands
A source type or place uses ordinary names. This applies recursively to the element type of a list, a list iterator or an array. Source places may include transferred places, computed indices and calls
that supply a location. Each such call is a source expression with an
internal key beginning with `$ref`. Source expressions include inferred calls, methods, copies, transfers, binary and unary operations, list and array construction, functions used as values and calls of values. A function type in source names no hidden variable in its parameters or its result. The same grammar applies to every operand and index. Explicit temporary fills and expression cleanups occur only in the form with explicit ownership.
:::

:::readable MojoGrimoire.Core.Stmt.sourceSyntax MojoGrimoire.Core.sourceBlock MojoGrimoire.Core.Stmt.IsSource
A source block consists of source statements. Each declaration and reference binds an ordinary name, all expressions belong to source, and the same conditions hold inside both branches of a conditional and a loop body. Strict and conditional destruction statements occur only in the form with explicit ownership.
:::

:::readable MojoGrimoire.Core.Stmt.IsSource.decl_name MojoGrimoire.Core.sourceBlock_iff
An ordinary declaration in source cannot bind a name beginning with `%`. Every member of a source block is a source statement, including each member of its nested source blocks.
:::

:::readable MojoGrimoire.Core.FunDecl.sourceSyntax MojoGrimoire.Core.StructDecl.sourceSyntax MojoGrimoire.Core.Program.IsSource
The grammar covers a program’s functions, fields, methods, destructor and initializers. A struct declaration binds a non-keyword identifier token or a name in backticks, and a type of tuples or of optional values that the program uses is declared under its own text. So is a type of files or paths that the program uses but cannot name, and the type of a type's name that it uses as a value. It includes earlier initializer declarations retained for diagnosis. Source syntax admits both complete and incomplete declaration and member orders. Its grammar is independent of the program’s type and ownership validity.
:::

:::readable MojoGrimoire.Core.StructDecl.sourceSyntax_not_hidden MojoGrimoire.Core.Program.IsSource.findHidden
When a variable hides the name of a type, the type use retains that information. A source struct cannot declare the internal name used to represent such a hidden type.
:::

:::readable MojoGrimoire.Core.SourceProgram.ofCore? MojoGrimoire.Core.SourceProgram.ofCore?_isSome
Source recognition succeeds exactly for programs in the grammar and preserves their original syntax.
:::

:::readable MojoGrimoire.Core.SourceProgram MojoGrimoire.Core.ElaboratedProgram
A source program carries evidence that all its declarations use source syntax. Its form for execution contains explicit ownership operations available during validation and execution.
:::

```pins
MojoGrimoire.Core.Ty.sourceNames 12587453359694680453

MojoGrimoire.Core.Place.sourceSyntax 9992195893561892901

MojoGrimoire.Core.Expr.sourceSyntax 10769509328306871171

MojoGrimoire.Core.sourceOperands 826851646643229925

MojoGrimoire.Core.Stmt.sourceSyntax 1144584621727766874

MojoGrimoire.Core.sourceBlock 16630026792874077620

MojoGrimoire.Core.Stmt.IsSource 7396849810147481126

MojoGrimoire.Core.Stmt.IsSource.decl_name 3323276570609627688

MojoGrimoire.Core.sourceBlock_iff 2923033711555252239

MojoGrimoire.Core.FunDecl.sourceSyntax 5403470712437233405

MojoGrimoire.Core.StructDecl.sourceSyntax 3838454286453238842

MojoGrimoire.Core.Program.IsSource 16089228113659267738

MojoGrimoire.Core.StructDecl.sourceSyntax_not_hidden 7520661812265161517

MojoGrimoire.Core.Program.IsSource.findHidden 14352799176765887531

MojoGrimoire.Core.SourceProgram.ofCore? 4588132588113116601

MojoGrimoire.Core.SourceProgram.ofCore?_isSome 9444298773688187481

MojoGrimoire.Core.SourceProgram 17604528485040796937

MojoGrimoire.Core.ElaboratedProgram 12895796664875514228

MojoGrimoire.Core.FnParams.sourceNames 15121357945811327890
```
