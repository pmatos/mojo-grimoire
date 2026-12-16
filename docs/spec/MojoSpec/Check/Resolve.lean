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

:::moduleDocs
:::

The declarations that Mojo may resolve before a function's own
signature, as far as validation needs them to order the errors of a
signature.

Mojo resolves, in the order of first occurrence by name, each free
function's signature and each struct's fields and initializer, then each
struct's methods; and it resolves a declaration that a body checked before
the function calls or uses where that body refers to it. Validation does not follow that order yet. Before it reports an error that
Mojo finds as it resolves a signature, it asks which declarations
may come first. It answers broadly, by name: everything declared before
the function, and everything whose name appears in the text of what it
has already, until nothing more joins. The human chose this broad rule
on 2026-12-02 over a precise walk of what Mojo resolves: it may
take in more than Mojo resolves, which only keeps the error that
validation reported before, never a wrong one.

:::readable MojoGrimoire.Check.tyStructs MojoGrimoire.Check.paramsStructs MojoGrimoire.Check.exprNames MojoGrimoire.Check.exprsNames MojoGrimoire.Check.placeNames MojoGrimoire.Check.stmtsNames
*Definition: the names a body uses.* A type names its struct, and the
struct of its elements and of the parameters and result of a function
type, at any depth. An expression names the functions it uses as values,
the functions and structs it calls or constructs, the methods it calls, the structs of
its literals' types, the variables and fields that its places reach, and
the names in its operands and in the indices of its places. A block also
names the variables it declares. A block names those of its statements, and the structs of its
declarations' types. The destruction of values's strict and conditional drops contribute no
names.
:::

:::readable MojoGrimoire.Check.isMethod MojoGrimoire.Check.resolvedBefore
*Definition: what may resolve before a signature.* The set starts with
the functions and structs before a free function in type order. If
`f()`, `g(x: Nope)` and `f(mut a: Int) -> ref [a] Int` occur in
that order, the second `f` comes before `g`. Its origin fails before
the unknown type `Nope`. For a method, start with every function
and struct, the members of earlier structs and the earlier members of
the method's own struct. The set grows by name until nothing more joins: a
function, a struct or a method joins when its name appears in the text of
what has joined, and a struct also when one of its fields' names does.
Before a method, the earlier members are already included, so adding a
struct does not bring its other methods into the set. Every operator
method joins. The current declaration contributes no names. Its signature
resolves the types it reaches separately, and the origin precedes any
call from the body. The walk ends as soon as
a round adds no declaration. The set may hold more than Mojo
resolves first, which only keeps the error reported before. A
method is matched by name in its struct's members (`isMethod`).
:::

```pins
MojoGrimoire.Check.tyStructs 14702657005571360012

MojoGrimoire.Check.exprNames 5264117331438529926

MojoGrimoire.Check.exprsNames 10515181044483768416

MojoGrimoire.Check.placeNames 1768685232885414399

MojoGrimoire.Check.stmtsNames 14537991918115695279

MojoGrimoire.Check.isMethod 4373007540331756542

MojoGrimoire.Check.resolvedBefore 4147344531325861235

MojoGrimoire.Check.paramsStructs 7901757875514067714
```
