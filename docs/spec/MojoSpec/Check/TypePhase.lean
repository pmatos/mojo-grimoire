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
own declaration in the order of the source, and then checks each struct's
members.

:::readable MojoGrimoire.Check.declFun MojoGrimoire.Check.laterDecl MojoGrimoire.Check.laterDecls
*Rule: a later function of one name.* A free function that has the name
of an earlier one, and is no overload of it, is checked where the first
of its name stands, once the first one's signature, shape and body are
checked, and before every later declaration. Its signature is resolved
first, as any free function's is, so an unknown type or a repeated
parameter name is its error. For example, given `f(x: Int) -> Int`
and `f(x: Bool) -> Nope`, an undeclared `Nope` is an error even in a
program whose only call is `f(1)`.
A later declaration with a valid signature that does not form an
overload redefines the first, `duplicate`,
whatever its parameter names and its result. A second `main` that takes
anything but `out` parameters has instead the wrong shape for a `main`,
`noMain`, as it would have as the first. A third declaration of the name
is never reached.
:::

:::readable MojoGrimoire.Check.checkTypes
*Rule: the type phase.* The type phase follows Mojo's first pass. First, no
struct has the name of another struct or of a function. Then, in the
order of the declarations in the source, each free function, its name
checked, then that it has at most one `out` parameter, and then its
signature resolved at the function's place, with `main`'s parameters and
result resolved before it must take nothing and return nothing, before its
body, and after that body the later functions of its name
(`laterDecls`); and each struct's
own declaration, resolved unless a struct before it resolved it
(`resolveStruct`). Last,
each struct's members, in the order of the declarations, and a method
that redefines an earlier one of its name rejected with them, by name. A body that can reach its end without returning the result
it declares is not rejected there: the type phase gives it to the flow
phase. Every body is checked from the structs that the declarations
resolve in their order (`resolvedInOrder`).
:::

```pins
MojoGrimoire.Check.declFun 6089765858146703359

MojoGrimoire.Check.laterDecl 893357811499685849

MojoGrimoire.Check.laterDecls 15679941154939423479

MojoGrimoire.Check.checkTypes 18191790513643826030
```
