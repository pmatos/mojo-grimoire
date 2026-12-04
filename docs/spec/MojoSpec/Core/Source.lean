import VersoManual
import MojoGrimoire.Core.Source
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Source syntax and explicit ownership" =>

:::moduleDocs (fingerprint := "7922519832614111174")
:::

:::readable MojoGrimoire.Core.Ty.sourceNames MojoGrimoire.Core.Place.sourceSyntax MojoGrimoire.Core.Expr.sourceSyntax MojoGrimoire.Core.sourceOperands (fingerprint := "1429428829481760344")
A source type or place uses ordinary names. Source places may include transferred places and computed indices. Source expressions include inferred calls, methods, copies, transfers, binary and unary operations, and list and array construction. The same grammar applies to every operand and index. Explicit temporary fills and expression cleanups occur only in the form with explicit ownership.
:::

:::readable MojoGrimoire.Core.Stmt.sourceSyntax MojoGrimoire.Core.sourceBlock MojoGrimoire.Core.Stmt.IsSource (fingerprint := "16606196558699575762")
A source block consists of source statements. Each declaration and reference binds an ordinary name, all expressions belong to source, and the same conditions hold inside both branches of a conditional and a loop body. Strict and conditional destruction statements occur only in the form with explicit ownership.
:::

:::readable MojoGrimoire.Core.Stmt.IsSource.decl_name MojoGrimoire.Core.sourceBlock_iff (fingerprint := "13865103876306050796")
An ordinary declaration in source cannot bind a name beginning with `%`. Every member of a source block is a source statement, including each member of its nested source blocks.
:::

:::readable MojoGrimoire.Core.FunDecl.sourceSyntax MojoGrimoire.Core.StructDecl.sourceSyntax MojoGrimoire.Core.Program.IsSource (fingerprint := "15925673529651890776")
The grammar covers a program’s functions, fields, methods, destructor and initializers. A struct declaration binds a non-keyword identifier token. It includes earlier initializer declarations retained for diagnosis. Source syntax admits both complete and incomplete declaration and member orders. Its grammar is independent of the program’s type and ownership validity.
:::

:::readable MojoGrimoire.Core.StructDecl.sourceSyntax_not_hidden MojoGrimoire.Core.Program.IsSource.findHidden (fingerprint := "8772540231692197049")
When a variable hides the name of a type, the type use retains that information. A source struct cannot declare the internal name used to represent such a hidden type.
:::

:::readable MojoGrimoire.Core.SourceProgram.ofCore? MojoGrimoire.Core.SourceProgram.ofCore?_isSome (fingerprint := "5178491328698860495")
Source recognition succeeds exactly for programs in the grammar and preserves their original syntax.
:::

:::readable MojoGrimoire.Core.SourceProgram MojoGrimoire.Core.ElaboratedProgram (fingerprint := "12470081966392427506")
A source program carries evidence that all its declarations use source syntax. Its form for execution contains explicit ownership operations available during validation and execution.
:::
