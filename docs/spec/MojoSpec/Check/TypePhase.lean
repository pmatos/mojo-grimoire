import VersoManual
import MojoGrimoire.Check.TypePhase
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.TypePhase`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The type phase: readable blocks" =>

:::moduleDocs (fingerprint := "3306385740444248013")
:::

The type phase resolves each free function's signature and each struct's
own declaration in the order of the source, and then checks each struct's
members.

:::readable MojoGrimoire.Check.resolveTypes MojoGrimoire.Check.resolveSignature (fingerprint := "5142720192675961536")
*Rule: a signature resolves the structs it names.* The types of the
parameters resolve in their order, and then the result. A list or an array of a struct, under any number of lists and
arrays, resolves that struct's declaration at the function's place, as a
field does (`resolveStruct`). A parameter of the struct's own type
resolves nothing, and so does a type in the body. A type that no
declaration names is the error at the function, before a later
parameter's struct.
:::

:::readable MojoGrimoire.Check.checkTypes (fingerprint := "4298335022619903398")
*Rule: the type phase.* The type phase follows Mojo's first pass. First, no
struct has the name of another struct or of a function. Then, in the
order of the declarations in the source, each free function, its name and
conventions checked and then its signature resolved, so that a struct that
a list or an array parameter or result reaches is resolved at the
function's place, with `main`'s parameters and result resolved before it
must take nothing and return nothing, before its body, and
a function of the name of an earlier one at its place; and each struct's
own declaration, resolved unless a struct before it resolved it
(`resolveStruct`), and then no two of its methods have one name. Last,
each struct's members, in the order of the declarations. A body that can reach its end without returning the result
it declares is not rejected there: the type phase gives it to the flow
phase.
:::
