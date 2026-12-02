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

:::moduleDocs (fingerprint := "16446160594505089075")
:::

:::readable MojoGrimoire.Check.tyStructs MojoGrimoire.Check.exprNames MojoGrimoire.Check.exprsNames MojoGrimoire.Check.placeNames MojoGrimoire.Check.stmtsNames (fingerprint := "10028455997981973549")
*Definition: the names a body uses.* A type names its struct, and the
struct of its elements, at any depth. An expression names the functions
and structs it calls or constructs, the methods it calls, the structs of
its literals' types, and the names in its operands and in the indices of
its places. A block names those of its statements, and the structs of its
declarations' types.
:::

:::readable MojoGrimoire.Check.resolvedBefore (fingerprint := "2984191063268153593")
*Definition: what resolves before a signature.* Before a free function,
the compiler resolves the functions and the structs declared before it,
each struct with its fields and its initializer; before a method, every
function and struct, the methods of the structs before its own, and the
methods of its own struct before it. With them it resolves the
functions, the methods and the structs that their bodies name, a method
by its name in any struct and every operator method, and the structs that
those name in their signatures and, through any number of fields, in
their fields (#231).
:::
