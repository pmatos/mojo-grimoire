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

:::moduleDocs (fingerprint := "15916598030272567776")
:::

The declarations that the compiler may resolve before a function's own
signature, as far as the checker needs them to order the errors of a
signature (#225, #231).

The compiler resolves, in the order of the declarations, each free
function's signature and each struct's fields and initializer, then each
struct's methods; and it resolves a declaration that a body checked before
the function calls or uses where that body refers to it (#231). The
checker does not follow that order yet. Before it reports an error that
the compiler finds as it resolves a signature, it asks which declarations
may come first. It answers broadly, by name: everything declared before
the function, and everything whose name appears in the text of what it
has already, until nothing more joins. The human chose this broad rule
on 2026-12-02 over a precise walk of what the compiler resolves: it may
take in more than the compiler resolves, which only keeps the error that
the checker reported before, never a wrong one.

:::readable MojoGrimoire.Check.tyStructs MojoGrimoire.Check.exprNames MojoGrimoire.Check.exprsNames MojoGrimoire.Check.placeNames MojoGrimoire.Check.stmtsNames (fingerprint := "5800458892374200598")
*Definition: the names a body uses.* A type names its struct, and the
struct of its elements, at any depth. An expression names the functions
and structs it calls or constructs, the methods it calls, the structs of
its literals' types, the variables and fields that its places reach, and
the names in its operands and in the indices of its places. A block also
names the variables it declares. A block names those of its statements, and the structs of its
declarations' types. Elaboration's strict and conditional drops contribute no
names.
:::

:::readable MojoGrimoire.Check.isMethod MojoGrimoire.Check.resolvedBefore (fingerprint := "7841297645850604165")
*Definition: what may resolve before a signature.* The set starts with
the functions and the structs declared before a free function; before a
method, with every function and struct, and the members of the structs
declared before the method's own and of its own before it, in the order
of the declarations. It grows by name until nothing more joins: a
function, a struct or a method joins when its name appears in the text of
the function's signature and body, or of what has joined, and a struct
also when one of its fields' names does. Every operator method joins, and
the function or method being checked is excluded. The walk ends as soon as
a round adds no declaration. The set may hold more than the compiler
resolves first, which only keeps the error reported before (#231). A
method is matched by name in its struct's members (`isMethod`).
:::
