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

#doc (Manual) "Self in methods: readable blocks" =>

:::moduleDocs (fingerprint := "9682044569713599941")
:::

`Self` in the methods of a struct.

Inside a struct's methods, its initializers and its destructor, the type
`Self` is the struct itself: in the types of parameters and results, of
the variables declared and of the literals `List[Self]()` and
`List[Self](…)`, and `Self(…)` constructs the struct. The parser reads
`Self` as the name of a struct, and this pass replaces it, before
inference. The ruling on #191 brings `Self` as a parameter type into the
model, which every operator method that takes another value of its struct
needs. `Self` as the type of a field, and outside a struct, is left as it
is: the checker rejects the struct that no program declares (#203).

:::readable MojoGrimoire.Parse.Ty.withSelf MojoGrimoire.Parse.Place.withSelf MojoGrimoire.Parse.Expr.withSelf MojoGrimoire.Parse.Expr.listWithSelf MojoGrimoire.Parse.Stmt.withSelf MojoGrimoire.Parse.Stmt.blockWithSelf (fingerprint := "13193531421847894848")
*Definition: replacing Self.* `Self` is replaced by the struct $`S` in a
type, also inside a list or an array type, and in every type that a
place, an expression or a statement holds: the type of a declared
variable, of a list literal and of $`\mathsf{List}[u](\ldots)`.
:::

:::readable MojoGrimoire.Parse.FunDecl.withSelf MojoGrimoire.Parse.resolveSelf (fingerprint := "11119980722596564454")
*Definition: Self in a program.* In each struct's methods, initializers and
destructor, `Self` is the struct: in the types of their parameters and
results, and inside their bodies. The fields of a struct, and the
functions of the program, keep `Self` as written.
:::
