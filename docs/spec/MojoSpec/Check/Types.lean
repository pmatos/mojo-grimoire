import VersoManual
import MojoGrimoire.Check.Types
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Types`
(ADR-2026-11-15-2030). Each block explains a declaration of that module and
pins its fingerprint.
-/

#doc (Manual) "Programs: the phases" =>

:::moduleDocs (fingerprint := "7839762331615690170")
:::

The type phase checks a program's declarations, and the flow phase its
bodies, in the order of Mojo's passes.

:::readable MojoGrimoire.Check.checkTypes MojoGrimoire.Check.declBodies MojoGrimoire.Check.checkFlow (fingerprint := "12470914135838186790")
*Rule: programs.* A program is checked in three phases, the type phase,
the flow phase and the instantiation phase
(`MojoGrimoire.Check.checkProgram`), and is rejected with the first error
of the first phase that finds one: Mojo reports its errors in
tiers.

The type phase follows Mojo's first pass. First, no
struct has the name of another struct or of a function. Then, in the
order of the declarations in the source, each free function, `main`'s
parameters and result resolved before it must take nothing and return
nothing, before its conventions and body, and
a function of the name of an earlier one at its place; and each struct's
own declaration, resolved unless a struct before it resolved it
(`resolveStruct`). Last,
each struct's members, in the order of the declarations, and a method
that redefines an earlier one of its name rejected with them, by name. A
body that can reach its end without returning the result
it declares is not rejected there: the type phase gives it to the flow
phase.

The flow phase follows Mojo's pass manager. First,
the first missing return in the order of the declarations is rejected.
Then each body is checked in the order of the declarations, the members
of the structs interleaved with the free functions (`declBodies`), up to
every stage. When that finds a value that may not end, it is checked again
up to the stage of uses, whose error comes first: so a value that may not
end comes after the body's uses and what it leaves at a return.
Last, `main` must be declared.
:::
