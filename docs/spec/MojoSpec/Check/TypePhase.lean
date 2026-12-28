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

:::moduleDocs
:::

The type phase resolves each free function's signature and each struct's
own declaration in order of first occurrence by name, and then checks
each struct's members.

:::readable MojoGrimoire.Check.laterDecl MojoGrimoire.Check.laterDecls
*Rule: a later function of one name.* A free function that has the name
of an earlier one, and is no overload of it, is checked where the first
of its name stands, once the first one's signature, shape and body are
checked, and before every later declaration. Its signature is resolved
first, as any free function's is, so an unknown type or a repeated
parameter name is its error. For example, given `f(x: Int) -> Int`
and `f(x: Bool) -> Nope`, an undeclared `Nope` is an error even in a
program whose only call is `f(1)`.
Its decorators that Mojo knows come next.
A later declaration with a valid signature that does not form an
overload redefines the first, `duplicate`,
whatever its parameter names and its result. A second `main` that takes
anything but `out` parameters has instead the wrong shape for a `main`,
`noMain`, as it would have as the first. A third declaration of the name
is never reached.
:::

:::readable MojoGrimoire.Check.checkTypes
*Rule: the type phase.* The type phase follows Mojo's first pass. First come
the names that the file declares (`checkFileNames`), and then the decorators of its
constants (`constantDecorators`). Then the type phase
visits the declarations by name (`typeOrder`). For each free function
it checks the name, then that the function has at most one `out`
parameter, and then resolves the signature (`resolveDecl`). After resolving the
parameters and result of `main` it requires that `main` take nothing,
return nothing and raise nothing but an `Error`. The body comes next, and after it
a decorator of the function that Mojo does not know (`unknownDecorators`), before the next
overload's signature or a redefinition (`laterDecls`). At each struct it resolves
the struct's own declaration unless a struct before it resolved it
(`resolveDecl`). Last it visits each struct's members in declaration
order, grouping them by name. A method that redefines an earlier one
of its name is rejected there. Then a type in a body that asks more of a type parameter than its bounds
give (`unprovenName?`) is a `typeMismatch`. A missing return is left to the flow
phase. Every body starts with the structs already resolved in type
order (`resolvedInOrder`). In a program of several files, the main file is
visited whole, the members of its structs included, before the declarations
of the others.
:::

```pins
MojoGrimoire.Check.laterDecl 11711701937896499511

MojoGrimoire.Check.laterDecls 1011331883021611340

MojoGrimoire.Check.checkTypes 11906267141406968665

```
