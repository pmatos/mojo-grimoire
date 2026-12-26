import VersoManual
import MojoGrimoire.Parse.CallNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.CallNames` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The names that a body calls: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Ty.structNames MojoGrimoire.Parse.FnParams.structNames MojoGrimoire.Parse.namedValue MojoGrimoire.Parse.Place.callNames MojoGrimoire.Parse.Expr.callNames MojoGrimoire.Parse.Expr.listCallNames MojoGrimoire.Parse.Stmt.callNames MojoGrimoire.Parse.Stmt.blockCallNames
*Definition: the names that a body calls.* They are the functions that its
statements call and the structs in the types written there, those in the type of an
argument included. A type of the library before a member that the program names
counts, as in `Atomic[Int].load(p)`, and so does the type that a call of a C function
gives. A statement that prints calls `print`. A name that stands
for a value is told apart from one that is called. An instance of a generic function
counts as both when it is a value.
:::

:::readable MojoGrimoire.Parse.methodValueMark MojoGrimoire.Parse.destructorName
*Definition: methods among these names.* A method that stands as a function value has a
name that no program can write. The destructor of a struct is `__deinit__`, and naming it
as a member, as in `x^.__deinit__()`, counts as a call of it.
:::

:::readable MojoGrimoire.Parse.FunDecl.emptyBrackets MojoGrimoire.Parse.callsEmptyBrackets
*Definition: calls with empty brackets.* A function has one when its body calls some `f[](x)`,
and a program when one of its functions, methods or initializers has.
:::

```pins
MojoGrimoire.Parse.Place.callNames 7887177171513562703

MojoGrimoire.Parse.Expr.callNames 6778790457024166239

MojoGrimoire.Parse.Expr.listCallNames 3638063698436451606

MojoGrimoire.Parse.Stmt.callNames 16601492735603956182

MojoGrimoire.Parse.Stmt.blockCallNames 16307860791541051502

MojoGrimoire.Parse.Ty.structNames 3902472229289980742

MojoGrimoire.Parse.FnParams.structNames 17090262890851030719

MojoGrimoire.Parse.namedValue 6364224630858686277

MojoGrimoire.Parse.methodValueMark 12260118351819403827

MojoGrimoire.Parse.destructorName 1184053550795589864

MojoGrimoire.Parse.FunDecl.emptyBrackets 3831800046635808773

MojoGrimoire.Parse.callsEmptyBrackets 10538446319971161947
```
