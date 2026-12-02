import VersoManual
import MojoGrimoire.Check.Resolve
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Resolve`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Resolution before a signature: readable blocks" =>

:::moduleDocs (fingerprint := "1232126590561500792")
:::

:::readable MojoGrimoire.Check.tyStructs MojoGrimoire.Check.exprNames MojoGrimoire.Check.exprsNames MojoGrimoire.Check.placeNames MojoGrimoire.Check.stmtsNames (fingerprint := "1441380985543274117")
*Definition: the names a body uses.* A type names its struct, and the
struct of its elements, at any depth. An expression names the functions
and structs it calls or constructs, the methods it calls, the structs of
its literals' types, the fields that its places reach, and the names in
its operands and in the indices of its places. A block names those of its statements, and the structs of its
declarations' types.
:::

:::readable MojoGrimoire.Check.readElemStructs MojoGrimoire.Check.isMethod MojoGrimoire.Check.resolvedBefore (fingerprint := "4995253808649343262")
*Definition: what resolves before a signature.* Before a free function,
the compiler resolves the functions and the structs declared before it,
each struct with its fields and its initializer. Before a method, it
resolves every function and struct, and the members of the structs
declared before the method's own and of its own before the method, in the
order of the declarations, their initializers and destructors among them.
With them it resolves the functions, the methods and the structs that the
bodies of those functions and members name: a method by its name in any
struct, every operator method, and a struct when a body reaches a field
of a name it declares. Then the structs that the signatures name: the
elements of a `read` list or array parameter, of the function and of
those before it, the result of those before it, and any type of a
function or method called; and, through any number of fields, the structs
of the elements of a field that is a list or an array (#231).
:::
